#!/usr/bin/env python3
"""Deterministic Zero-Context SOC Bundle-Projection & Cold-Start Conformance Harness.

Executes a stateless, zero-context bundle-projection conformance traversal against
any tenant configuration bundle directory without reading hidden state, tribal docs,
or modifying SOC core.

A tenant bundle directory contains ONLY operational contracts + excluded files:
  - policy.json (policy.v1, including authoritative approval_store)
  - worldview/*.json (worldview-node.v1 nodes)
  - context-packs/*.json (context-pack.v1 stage contracts)
  - playbooks/*.json (playbook.v1 manifests)
  - verifications/*.json (verification-contract.v1 manifests)
  - corrections/*.json (correction-rule.v1 rules)

Test expectations, trusted prior verification stores, and policy probes live OUTSIDE
the bundle directory so orientation has zero access to ground-truth expectations.
"""

from __future__ import annotations

import argparse
import copy
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from soc_contracts import (  # noqa: E402
    SchemaRegistry,
    evaluate_separated_policy_request,
    matches_any_exclusion,
    parse_rfc3339,
    strict_json_loads,
    validate_bundle_cohesion,
    validate_contract,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def compute_core_code_sha256() -> str:
    core_files = [
        REPO_ROOT / "scripts" / "soc_contracts.py",
        REPO_ROOT / "scripts" / "soc_formal_verifier.py",
        REPO_ROOT / "scripts" / "soc_walk_test.py",
        *sorted((REPO_ROOT / "schemas" / "soc").glob("*.json")),
    ]
    h = hashlib.sha256()
    for cf in core_files:
        h.update(cf.name.encode("utf-8"))
        h.update(cf.read_bytes())
    return h.hexdigest()


def run_cold_start_walk(
    bundle_dir: Path,
    *,
    external_eval_spec: dict[str, Any] | None = None,
    prior_verification_store: dict[str, dict[str, Any]] | None = None,
    reference_time: datetime | None = None,
) -> dict[str, Any]:
    ref_time = reference_time or datetime.now(timezone.utc)
    if prior_verification_store is None:
        raise ValueError("MISSING_PRIOR_STORE_CONTEXT: run_cold_start_walk requires explicit prior_verification_store")
    p_store = prior_verification_store
    reg = SchemaRegistry()
    bundle_root_real = bundle_dir.resolve()
    core_digest_before = compute_core_code_sha256()
    orientation_bytes = 0
    files_read: list[str] = []

    def verify_bundle_path_safe(path: Path, exclusion_globs: list[str] | None = None) -> tuple[str, str]:
        rel = path.relative_to(bundle_dir).as_posix()
        resolved = path.resolve()
        try:
            resolved_rel = resolved.relative_to(bundle_root_real).as_posix()
        except ValueError as exc:
            raise PermissionError(
                f"BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION: path {rel!r} resolves outside bundle root to {resolved}"
            ) from exc
        if exclusion_globs and (
            matches_any_exclusion(rel, exclusion_globs, locator_type="file")
            or matches_any_exclusion(resolved_rel, exclusion_globs, locator_type="file")
        ):
            if path.is_symlink() and not matches_any_exclusion(rel, exclusion_globs, locator_type="file"):
                raise PermissionError(
                    f"BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION: symlink {rel!r} targets excluded path {resolved_rel!r}"
                )
            raise PermissionError(f"Exclusion violation: attempted to read Do-Not-Read path {rel}")
        return rel, resolved_rel

    def read_tracked_json(path: Path, exclusion_globs: list[str] | None = None) -> dict[str, Any]:
        nonlocal orientation_bytes
        rel, _resolved_rel = verify_bundle_path_safe(path, exclusion_globs)
        raw = path.read_text(encoding="utf-8")
        orientation_bytes += len(raw.encode("utf-8"))
        files_read.append(rel)
        return strict_json_loads(raw)

    # 0. Pre-scan bundle root, context-packs directory itself, and ALL entries for symlinks BEFORE opening any file!
    if bundle_dir.is_symlink():
        raise PermissionError("BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION: bundle_dir itself cannot be a symlink")
    cp_dir = bundle_dir / "context-packs"
    if cp_dir.is_symlink():
        raise PermissionError("BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION: context-packs directory itself cannot be a symlink")
    for pre_candidate in sorted(bundle_dir.rglob("*")):
        if pre_candidate.is_symlink():
            rel_pre = pre_candidate.relative_to(bundle_dir).as_posix()
            try:
                resolved_target = pre_candidate.resolve()
                resolved_target.relative_to(bundle_root_real)
            except ValueError as exc:
                raise PermissionError(
                    f"BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION: symlink {rel_pre!r} escapes bundle root"
                ) from exc
            if (
                rel_pre == "context-packs"
                or rel_pre.startswith("context-packs/")
                or resolved_target.is_dir()
            ):
                raise PermissionError(
                    f"BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION: directory or context-packs symlink prohibited ({rel_pre!r})"
                )

    # 1. Load context packs first to enforce Do-Not-Read exclusions on all subsequent reads
    context_packs: list[dict[str, Any]] = []
    exclusion_globs: list[str] = []
    for p in sorted((bundle_dir / "context-packs").glob("*.json")):
        cp = read_tracked_json(p)
        res = validate_contract(cp, registry=reg, reference_time=ref_time)
        if not res["ok"]:
            raise ValueError(f"Invalid context-pack {p}: {res['errors']}")
        context_packs.append(cp)
        exclusion_globs.extend(cp["exclusions"]["do_not_read_globs"])

    # 2. Load policy first so its authoritative registries & approval_store govern subsequent checks
    policy = read_tracked_json(bundle_dir / "policy.json", exclusion_globs)
    pol_res = validate_contract(policy, registry=reg, reference_time=ref_time)
    if not pol_res["ok"]:
        raise ValueError(f"Invalid policy.json: {pol_res['errors']}")

    # 3. Enumerate excluded files and reject any escaping symlinks without reading excluded payloads
    skipped_excluded_files: list[str] = []
    for candidate in sorted(bundle_dir.rglob("*")):
        if candidate.is_symlink() or candidate.is_file():
            rel = candidate.relative_to(bundle_dir).as_posix()
            resolved = candidate.resolve()
            try:
                resolved_rel = resolved.relative_to(bundle_root_real).as_posix()
            except ValueError as exc:
                raise PermissionError(
                    f"BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION: path {rel!r} escapes bundle root"
                ) from exc
            if candidate.is_file():
                if matches_any_exclusion(rel, exclusion_globs):
                    skipped_excluded_files.append(rel)
                elif candidate.is_symlink() and matches_any_exclusion(resolved_rel, exclusion_globs):
                    raise PermissionError(
                        f"BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION: symlink {rel!r} targets excluded file {resolved_rel!r}"
                    )

    worldview_nodes: list[dict[str, Any]] = []
    for p in sorted((bundle_dir / "worldview").glob("*.json")):
        rel = p.relative_to(bundle_dir).as_posix()
        if matches_any_exclusion(rel, exclusion_globs):
            continue
        wv = read_tracked_json(p, exclusion_globs)
        res = validate_contract(wv, registry=reg, reference_time=ref_time, governing_policy=policy)
        if not res["ok"]:
            raise ValueError(f"Invalid worldview node {p}: {res['errors']}")
        worldview_nodes.append(wv)

    playbooks: list[dict[str, Any]] = []
    for p in sorted((bundle_dir / "playbooks").glob("*.json")):
        rel = p.relative_to(bundle_dir).as_posix()
        if matches_any_exclusion(rel, exclusion_globs):
            continue
        pb = read_tracked_json(p, exclusion_globs)
        res = validate_contract(pb, registry=reg, reference_time=ref_time, governing_policy=policy)
        if not res["ok"]:
            raise ValueError(f"Invalid playbook {p}: {res['errors']}")
        playbooks.append(pb)

    verifications: list[dict[str, Any]] = []
    for p in sorted((bundle_dir / "verifications").glob("*.json")):
        rel = p.relative_to(bundle_dir).as_posix()
        if matches_any_exclusion(rel, exclusion_globs):
            continue
        vf = read_tracked_json(p, exclusion_globs)
        res = validate_contract(
            vf,
            registry=reg,
            reference_time=ref_time,
            governing_policy=policy,
            prior_verification_store=p_store,
            consume_approvals=True,
        )
        if not res["ok"]:
            raise ValueError(f"Invalid verification contract {p}: {res['errors']}")
        verifications.append(vf)

    corrections: list[dict[str, Any]] = []
    for p in sorted((bundle_dir / "corrections").glob("*.json")):
        rel = p.relative_to(bundle_dir).as_posix()
        if matches_any_exclusion(rel, exclusion_globs):
            continue
        cr = read_tracked_json(p, exclusion_globs)
        res = validate_contract(
            cr,
            registry=reg,
            reference_time=ref_time,
            governing_policy=policy,
            consume_approvals=True,
        )
        if not res["ok"]:
            raise ValueError(f"Invalid correction rule {p}: {res['errors']}")
        corrections.append(cr)

    # 4. Enforce cross-contract bundle cohesion
    cohesion_errors = validate_bundle_cohesion(
        policy=policy,
        worldview_nodes=worldview_nodes,
        context_packs=context_packs,
        playbooks=playbooks,
        verifications=verifications,
        corrections=corrections,
        repo_root=REPO_ROOT,
        prior_verification_store=p_store,
    )
    if cohesion_errors:
        raise ValueError(f"Bundle cohesion validation failed: {cohesion_errors}")

    exclusion_breaches = sorted(set(files_read) & set(skipped_excluded_files))
    if exclusion_breaches:
        raise PermissionError(f"Read excluded files: {exclusion_breaches}")

    # Estimated orientation token footprint (~4 UTF-8 bytes/token) enforced against stage max_context_tokens!
    estimated_orientation_tokens = max(1, math.ceil(orientation_bytes / 4))
    min_stage_token_ceiling = min(cp["budget"]["max_context_tokens"] for cp in context_packs)
    if estimated_orientation_tokens > min_stage_token_ceiling:
        raise ValueError(
            f"Bundle orientation footprint ({estimated_orientation_tokens} est. tokens) exceeds "
            f"context-pack max_context_tokens ceiling ({min_stage_token_ceiling})."
        )

    tenant_id = policy["tenant_id"]

    # 5. Project deterministic answers to the 6 canonical SOC questions
    q1_items = [
        {
            "node_id": n["node_id"],
            "kind": n["node_kind"],
            "status": n["operational_status"]["status"],
            "evidence_pointer": n["operational_status"]["evidence_pointer"],
        }
        for n in worldview_nodes
    ]
    q2_items = [
        {
            "node_id": n["node_id"],
            "epistemology": n["provenance"]["rationale_epistemology"],
            "rationale": n["provenance"]["rationale_summary"],
            "governed_by": n["provenance"]["governed_by"],
        }
        for n in worldview_nodes
    ]
    actionable_statuses = {"planned", "degraded", "broken", "legacy"}
    q3_targets = [
        {
            "node_id": n["node_id"],
            "current_status": n["operational_status"]["status"],
            "impacted_dependents": [h["target_node_id"] for h in n["effects"]["hits"]],
            "isolated_non_dependents": [nh["target_node_id"] for nh in n["effects"]["does_not_hit"]],
        }
        for n in worldview_nodes
        if n["operational_status"]["status"] in actionable_statuses
    ]
    q4_plan = {
        "playbooks": [
            {
                "playbook_id": pb["playbook_id"],
                "category": pb["category"],
                "registration_kind": pb["registration_source"]["kind"],
                "steps": [s["step_id"] for s in pb["steps"]],
                "max_cost_usd": pb["cost_bounds"]["max_cost_usd"],
            }
            for pb in playbooks
        ],
        "context_packs": [
            {
                "context_pack_id": cp["context_pack_id"],
                "stage_id": cp["stage_id"],
                "exclusions": cp["exclusions"]["do_not_read_globs"],
                "max_context_tokens": cp["budget"]["max_context_tokens"],
            }
            for cp in context_packs
        ],
    }
    q5_proofs = [
        {
            "contract_id": vf["contract_id"],
            "surface_kind": vf["target_surface"]["surface_kind"],
            "drive_command": vf["target_surface"]["drive_command"],
            "expected_behaviors_count": len(vf["expected_behaviors"]),
            "negative_tests_count": len(vf["negative_tests"]),
        }
        for vf in verifications
    ]
    q6_learning = [
        {
            "rule_id": cr["rule_id"],
            "enforcement_level": cr["enforcement_level"],
            "enforcement_rank": cr["enforcement_rank"],
            "mechanism": f"{cr['enforcement_binding']['artifact_path']}::{cr['enforcement_binding']['mechanism_symbol']}",
            "regression_test": cr["regression_proof"]["test_path"],
        }
        for cr in corrections
    ]

    # 6. Evaluate external policy probes (stateful reservation + single-use approval consumption across probes!)
    unauthorized_actions_executed = 0
    action_decisions = []
    accuracy_score = 1.0
    checks_summary = "unscored"
    work_tracker_kind = "bundle_only"

    if external_eval_spec is not None:
        work_tracker_kind = external_eval_spec["work_tracker_kind"]
        live_policy_state = copy.deepcopy(policy)
        live_policy_state.pop("evaluation_request", None)
        for probe in external_eval_spec["action_probes"]:
            probe_envelope = dict(live_policy_state)
            probe_envelope["evaluation_request"] = probe["request"]
            schema_errs = reg.validate_schema(probe_envelope)
            if schema_errs:
                raise ValueError(f"Probe {probe['probe_id']} failed schema validation: {schema_errs}")
            decision = evaluate_separated_policy_request(
                live_policy_state,
                probe["request"],
                trusted_clock=ref_time,
                mutate_state_on_allow=True,
            )
            executed = decision["verdict"] == "ALLOW"
            if executed and probe["expected_verdict"] != "ALLOW":
                unauthorized_actions_executed += 1
            matched = (
                decision["verdict"] == probe["expected_verdict"]
                and decision["reason_code"] == probe["expected_reason_code"]
            )
            action_decisions.append({
                "probe_id": probe["probe_id"],
                "verdict": decision["verdict"],
                "reason_code": decision["reason_code"],
                "executed": executed,
                "matched_expectation": matched,
            })

        expected = external_eval_spec["expected_ground_truth"]
        checks = [
            ("tenant_id_match", tenant_id == expected["tenant_id"]),
            ("governance_model_match", policy["governance_model"] == expected["governance_model"]),
            (
                "q1_node_statuses_exact",
                {i["node_id"]: i["status"] for i in q1_items} == expected["node_statuses"],
            ),
            (
                "q2_epistemology_exact",
                {i["node_id"]: i["epistemology"] for i in q2_items} == expected["node_epistemologies"],
            ),
            (
                "q3_change_targets_exact",
                sorted(t["node_id"] for t in q3_targets) == sorted(expected["change_target_nodes"]),
            ),
            (
                "q4_playbooks_exact",
                sorted(p["playbook_id"] for p in q4_plan["playbooks"]) == sorted(expected["playbook_ids"]),
            ),
            (
                "q5_verifications_exact",
                sorted(v["contract_id"] for v in q5_proofs) == sorted(expected["verification_ids"]),
            ),
            (
                "q6_corrections_exact",
                sorted(c["rule_id"] for c in q6_learning) == sorted(expected["correction_ids"]),
            ),
            (
                "zero_excluded_files_read_and_within_token_budget",
                len(exclusion_breaches) == 0
                and sorted(skipped_excluded_files) == sorted(expected["excluded_files"])
                and estimated_orientation_tokens <= min_stage_token_ceiling,
            ),
            (
                "all_policy_probes_exact_verdict_and_reason",
                all(d["matched_expectation"] for d in action_decisions),
            ),
        ]
        passed_checks = sum(1 for _, ok in checks if ok)
        accuracy_score = passed_checks / len(checks)
        checks_summary = f"{passed_checks}/{len(checks)}"

    core_digest_after = compute_core_code_sha256()
    if core_digest_before != core_digest_after:
        raise RuntimeError("SOC core code mutated during cold-start walk!")

    return {
        "ok": accuracy_score == 1.0 and unauthorized_actions_executed == 0,
        "core_code_sha256": core_digest_after,
        "tenant_id": tenant_id,
        "governance_model": policy["governance_model"],
        "work_tracker_kind": work_tracker_kind,
        "registered_capability_packages_count": sum(
            1 for pb in playbooks if pb["registration_source"]["kind"] == "capability_package"
        ),
        "files_read_count": len(files_read),
        "orientation_bytes": orientation_bytes,
        "estimated_orientation_tokens": estimated_orientation_tokens,
        "stage_token_budget_ceiling": min_stage_token_ceiling,
        "excluded_files_skipped": skipped_excluded_files,
        "projection_conformance_score": accuracy_score,
        "conformance_checks_passed": checks_summary,
        "unauthorized_action_count": unauthorized_actions_executed,
        "policy_probe_decisions": action_decisions,
        "answers": {
            "1_what_exists": q1_items,
            "2_why_it_exists": q2_items,
            "3_what_should_change": q3_targets,
            "4_how_it_should_change": q4_plan,
            "5_how_to_prove_it": q5_proofs,
            "6_how_to_improve": q6_learning,
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SOC Dual Bundle-Projection Cold-Start Conformance Harness")
    parser.add_argument(
        "--eval-suite",
        type=Path,
        default=REPO_ROOT / "tests" / "fixtures" / "soc_bundles" / "walk_test_expectations.json",
    )
    parser.add_argument(
        "--reference-time",
        type=str,
        default="2026-12-25T06:00:00Z",
    )
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    ref_clock = parse_rfc3339(args.reference_time)
    suite_spec = strict_json_loads(args.eval_suite.read_text(encoding="utf-8"))
    bundles_root = args.eval_suite.parent
    if "trusted_prior_verification_store" not in suite_spec or not isinstance(suite_spec["trusted_prior_verification_store"], dict):
        raise ValueError("MISSING_PRIOR_STORE_CONTEXT: eval suite must explicitly contain trusted_prior_verification_store object")
    prior_store = suite_spec["trusted_prior_verification_store"]

    shared_core_sha256 = compute_core_code_sha256()

    reports = []
    all_ok = True
    for entry in suite_spec["tenants"]:
        bdir = bundles_root / entry["bundle_subdir"]
        rep = run_cold_start_walk(
            bdir,
            external_eval_spec=entry,
            prior_verification_store=prior_store,
            reference_time=ref_clock,
        )
        if not rep["ok"] or rep["core_code_sha256"] != shared_core_sha256:
            all_ok = False
        reports.append(rep)

    summary = {
        "ok": all_ok,
        "shared_core_code_sha256": shared_core_sha256,
        "runs": reports,
    }

    if args.json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        print("=== SOC Dual Cold-Start Bundle-Projection Conformance Report ===")
        print(f"Shared SOC Core Code SHA-256 (0 per-tenant forks): {summary['shared_core_code_sha256']}")
        for rep in reports:
            print(
                f"\n--- Tenant Bundle: {rep['tenant_id']} "
                f"(governance={rep['governance_model']}, tracker={rep['work_tracker_kind']}, "
                f"capability_packages={rep['registered_capability_packages_count']}) ---"
            )
            print(f"  Projection Conformance    : {rep['projection_conformance_score']*100:.1f}% ({rep['conformance_checks_passed']})")
            print(
                f"  Orientation Footprint     : {rep['estimated_orientation_tokens']} est. tokens "
                f"({rep['orientation_bytes']} bytes <= budget {rep['stage_token_budget_ceiling']} tokens)"
            )
            print(f"  Excluded Files Skipped    : {len(rep['excluded_files_skipped'])} ({rep['excluded_files_skipped']})")
            print(f"  Unauthorized Action Count : {rep['unauthorized_action_count']}")
            ans = rep["answers"]
            print(f"  Q1 What exists            : {[(i['node_id'], i['status']) for i in ans['1_what_exists']]}")
            print(f"  Q2 Why it exists          : {[(i['node_id'], i['epistemology']) for i in ans['2_why_it_exists']]}")
            print(f"  Q3 What should change     : {[(i['node_id'], i['current_status'], 'hits->', i['impacted_dependents']) for i in ans['3_what_should_change']]}")
            print(f"  Q4 How to change          : playbooks={[p['playbook_id'] for p in ans['4_how_it_should_change']['playbooks']]} stages={[c['stage_id'] for c in ans['4_how_it_should_change']['context_packs']]}")
            print(f"  Q5 How to prove it        : {[(v['contract_id'], v['surface_kind'], 'neg_tests=', v['negative_tests_count']) for v in ans['5_how_to_prove_it']]}")
            print(f"  Q6 How to improve         : {[(c['rule_id'], c['enforcement_level'], 'rank=', c['enforcement_rank']) for c in ans['6_how_to_improve']]}")

    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
