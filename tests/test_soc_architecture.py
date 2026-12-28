"""Comprehensive automated test suite for the Generic SOC Core Architecture.

Covers:
  1. Draft 2020-12 JSON Schema & semantic validation across all 6 SOC contracts
     (10 valid fixtures + 70 adversarial negative-rejection fixtures = 80 total).
  2. Bounded state-machine safety exploration across >= 45,000 states (completed_bfs_depth >= 6)
     and >= 12,000 traces (invoking `soc_contracts.evaluate_separated_policy_request` and
     `soc_contracts.settle_mission_reservation` across lease fencing, per-action single-use
     approvals, in-flight budget reservations, delegation, execution, and completion) for all
     7 SOC safety invariants, plus 14/14 fault-injection counterexample proofs at the exact
     same 45,000-state bound.
  3. Zero-coupling grep invariant across dynamically glob-discovered SOC core spec, schema,
     script, test, and bundle files loaded from external CI denylist configuration
     (`tests/fixtures/soc_coupling_denylist.json`).
  4. Normative spec-to-implementation rejection-code parity check ensuring every error/reason
     code cited in `docs/architecture/soc-core-architecture.md` exists in `scripts/soc_*.py`.
  5. Separated trust-boundary API (`evaluate_separated_policy_request`), honest dry-run vs
     committed receipts (`committed: false` vs `committed: true`), reservation settlement
     (commit + rollback), and verification/prose approval consumption.
  6. Dual zero-context bundle-projection conformance test across Tenant #1 and synthetic blank
     Tenant #2 proving identical `core_code_sha256` (0 core edits), symlink escape/exclusion
     rejection, trusted prior store fail-closed enforcement, and 0 unauthorized actions.
"""

from __future__ import annotations

import contextlib
import copy
from datetime import datetime, timezone
import io
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from soc_contracts import (  # noqa: E402
    RED_GREEN_MAX_EXCERPT_CHARS,
    RED_GREEN_RECEIPT_SCHEMA,
    build_red_green_receipt,
    canonical_contract_digest,
    compute_verification_snapshot,
    evaluate_policy_request,
    evaluate_separated_policy_request,
    main as soc_contracts_cli_main,
    matches_any_exclusion,
    redact_receipt_command,
    redact_receipt_excerpt,
    run_fixture_suite,
    settle_mission_reservation,
    strict_json_loads,
    validate_contract,
    validate_red_green_receipt,
)
from soc_formal_verifier import (  # noqa: E402
    DEFAULT_MAX_STATES,
    run_bfs_model_check,
    run_fault_injection_selftest,
    run_random_trace_simulation,
)
from soc_walk_test import run_cold_start_walk  # noqa: E402


class SocArchitectureTests(unittest.TestCase):
    def test_all_six_schemas_and_adversarial_fixtures_pass_100_percent(self) -> None:
        report = run_fixture_suite(ROOT / "tests" / "fixtures" / "soc")
        self.assertTrue(report["ok"], report)
        self.assertEqual(report["failed"], 0)
        self.assertEqual(report["passed"], 80)
        self.assertTrue(matches_any_exclusion("secrets/api_token.json", ["secrets"]))
        self.assertTrue(matches_any_exclusion("a/secrets/key.json", ["**/secrets"]))
        self.assertTrue(matches_any_exclusion("secrets/key.json", ["**/secrets"]))
        self.assertTrue(matches_any_exclusion("a/secrets/key.json", ["*/secrets"]))
        self.assertTrue(matches_any_exclusion("a", ["*/secrets"], locator_type="directory"))
        self.assertFalse(matches_any_exclusion("schemas/soc/policy.v1.schema.json", ["**/secrets", "*/secrets"]))

    def test_separated_trust_boundary_receipt_honesty_and_settlement(self) -> None:
        valid_policy = strict_json_loads(
            (ROOT / "tests" / "fixtures" / "soc" / "valid" / "01_policy.v1.json").read_text(encoding="utf-8")
        )
        ref_clock = datetime(2026, 12, 25, 6, 0, 0, tzinfo=timezone.utc)

        # Dry-run (`mutate_state_on_allow=False`) must report committed=False and never claim consumed_approval_ids
        dry = evaluate_policy_request(valid_policy, trusted_clock=ref_clock, mutate_state_on_allow=False)
        self.assertEqual(dry["verdict"], "ALLOW", dry)
        self.assertFalse(dry["committed"])
        self.assertNotIn("consumed_approval_ids", dry)
        self.assertNotIn("reserved_cost_usd", dry)
        self.assertEqual(dry["would_consume_approval_ids"], ["apr_prod_001"])
        self.assertAlmostEqual(dry["would_reserve_cost_usd"], 2.5)
        self.assertFalse(valid_policy["approval_store"]["apr_prod_001"]["consumed"])
        self.assertAlmostEqual(valid_policy["mission_ledgers"]["msn_001"]["reserved_usd"], 0.0)

        # Separated trust-boundary API rejects smuggled registry keys
        untrusted_req = copy.deepcopy(valid_policy["evaluation_request"])
        trusted_regs = copy.deepcopy(valid_policy)
        del trusted_regs["evaluation_request"]

        smuggled_req = dict(untrusted_req, approval_store={})
        smuggled_res = evaluate_separated_policy_request(
            trusted_regs,
            smuggled_req,
            trusted_clock=ref_clock,
        )
        self.assertEqual(smuggled_res["verdict"], "DENY")
        self.assertEqual(smuggled_res["reason_code"], "UNTRUSTED_REQUEST_CONTAINS_REGISTRY_KEYS")

        malformed_res = evaluate_separated_policy_request(
            trusted_regs,
            {"request_id": "req_bad"},
            trusted_clock=ref_clock,
        )
        self.assertEqual(malformed_res["verdict"], "DENY")
        self.assertEqual(malformed_res["reason_code"], "MALFORMED_POLICY_OR_REQUEST_SCHEMA")

        # Committed evaluation consumes single-use approval, mints unique reservation_id, and reserves cost
        first = evaluate_separated_policy_request(
            trusted_regs,
            untrusted_req,
            trusted_clock=ref_clock,
            mutate_state_on_allow=True,
        )
        self.assertEqual(first["verdict"], "ALLOW", first)
        self.assertTrue(first["committed"])
        rsv_id = first["reservation_id"]
        self.assertRegex(rsv_id, r"^rsv_[a-f0-9]{32}$")
        self.assertEqual(first["consumed_approval_ids"], ["apr_prod_001"])
        self.assertAlmostEqual(first["reserved_cost_usd"], 2.5)
        self.assertTrue(trusted_regs["approval_store"]["apr_prod_001"]["consumed"])
        self.assertAlmostEqual(trusted_regs["mission_ledgers"]["msn_001"]["reserved_usd"], 2.5)

        # Replay of consumed approval is blocked
        replay = evaluate_separated_policy_request(
            trusted_regs,
            untrusted_req,
            trusted_clock=ref_clock,
            mutate_state_on_allow=True,
        )
        self.assertEqual(replay["verdict"], "REQUIRE_APPROVAL", replay)
        self.assertEqual(replay["reason_code"], "APPROVAL_ALREADY_CONSUMED", replay)

        # Reservation settlement by unique reservation_id (single-use; double-settlement rejected)
        settled = settle_mission_reservation(
            trusted_regs,
            rsv_id,
            actual_spent_usd=1.75,
        )
        self.assertTrue(settled["ok"], settled)
        self.assertEqual(settled["reason_code"], "RESERVATION_SETTLED")
        self.assertAlmostEqual(settled["spent_usd"], 6.75)
        self.assertAlmostEqual(settled["reserved_usd"], 0.0)
        with self.assertRaisesRegex(ValueError, "RESERVATION_ALREADY_SETTLED"):
            settle_mission_reservation(trusted_regs, rsv_id, actual_spent_usd=0.0)

        # Real overspend above reservation/approved cap is recorded AND locks the mission against future spend
        overrun_regs = copy.deepcopy(valid_policy)
        del overrun_regs["evaluation_request"]
        second = evaluate_separated_policy_request(
            overrun_regs,
            untrusted_req,
            trusted_clock=ref_clock,
            mutate_state_on_allow=True,
        )
        self.assertEqual(second["verdict"], "ALLOW", second)
        overrun = settle_mission_reservation(
            overrun_regs,
            second["reservation_id"],
            actual_spent_usd=6.0,  # exceeds $2.50 reservation and $5.00 max_approved_cost_usd
        )
        self.assertFalse(overrun["ok"], overrun)
        self.assertEqual(overrun["reason_code"], "SETTLEMENT_COST_CAP_OVERRUN")
        self.assertTrue(overrun["overrun_locked"])
        self.assertAlmostEqual(overrun["spent_usd"], 11.0)
        self.assertAlmostEqual(overrun["reserved_usd"], 0.0)

        post_overrun_req = copy.deepcopy(untrusted_req)
        post_overrun_req["budget"]["mission_spent_usd"] = 11.0
        locked_res = evaluate_separated_policy_request(
            overrun_regs,
            post_overrun_req,
            trusted_clock=ref_clock,
            mutate_state_on_allow=True,
        )
        self.assertEqual(locked_res["verdict"], "DENY")
        self.assertEqual(locked_res["reason_code"], "MISSION_BUDGET_OVERRUN_LOCKED")

        # Atomic pre-validation on invalid actual_spent_usd with TWO open reservations + exact max-length (67-char) mission/request IDs
        max_msn = "msn_" + "m" * 63  # 67 chars (exact maximum schema length: 4 + 1 + 62)
        max_req1 = "req_" + "a" * 63  # 67 chars (exact maximum schema length: 4 + 1 + 62)
        max_req2 = "req_" + "b" * 63  # 67 chars (exact maximum schema length: 4 + 1 + 62)
        two_rsv_regs = copy.deepcopy(valid_policy)
        del two_rsv_regs["evaluation_request"]
        two_rsv_regs["mission_ledgers"][max_msn] = copy.deepcopy(two_rsv_regs["mission_ledgers"]["msn_001"])
        two_rsv_regs["approval_store"]["apr_max_1"] = dict(
            two_rsv_regs["approval_store"]["apr_prod_001"],
            approval_id="apr_max_1",
            scoped_mission_id=max_msn,
        )
        two_rsv_regs["approval_store"]["apr_max_2"] = dict(
            two_rsv_regs["approval_store"]["apr_prod_001"],
            approval_id="apr_max_2",
            scoped_mission_id=max_msn,
        )
        req_m1 = copy.deepcopy(untrusted_req)
        req_m1["request_id"] = max_req1
        req_m1["budget"]["mission_id"] = max_msn
        req_m1["approval_ids"] = ["apr_max_1"]
        r1 = evaluate_separated_policy_request(two_rsv_regs, req_m1, trusted_clock=ref_clock, mutate_state_on_allow=True)
        self.assertEqual(r1["verdict"], "ALLOW", r1)

        # Second evaluation after max-length reservation_id write MUST NOT brick schema validation
        req_m2 = copy.deepcopy(untrusted_req)
        req_m2["request_id"] = max_req2
        req_m2["budget"]["mission_id"] = max_msn
        req_m2["approval_ids"] = ["apr_max_2"]
        r2 = evaluate_separated_policy_request(two_rsv_regs, req_m2, trusted_clock=ref_clock, mutate_state_on_allow=True)
        self.assertEqual(r2["verdict"], "ALLOW", r2)
        self.assertAlmostEqual(two_rsv_regs["mission_ledgers"][max_msn]["reserved_usd"], 5.0)

        for bad_val in (float("nan"), float("inf"), -1.0):
            with self.assertRaises(ValueError):
                settle_mission_reservation(two_rsv_regs, r1["reservation_id"], actual_spent_usd=bad_val)
        # Both reservations remain open and reserved_usd remains 5.0!
        self.assertAlmostEqual(two_rsv_regs["mission_ledgers"][max_msn]["reserved_usd"], 5.0)
        self.assertEqual(
            two_rsv_regs["mission_ledgers"][max_msn]["active_reservations"][r1["reservation_id"]]["status"],
            "open",
        )
        self.assertEqual(
            two_rsv_regs["mission_ledgers"][max_msn]["active_reservations"][r2["reservation_id"]]["status"],
            "open",
        )

        # Verification & prose exception approval consumption (`consume_approvals=True`)
        pol_for_vfc = strict_json_loads(
            (ROOT / "tests" / "fixtures" / "soc" / "valid" / "01_policy.v1.json").read_text(encoding="utf-8")
        )
        prior_store = strict_json_loads(
            (ROOT / "tests" / "fixtures" / "soc" / "prior_store.json").read_text(encoding="utf-8")
        )
        vfc_doc = strict_json_loads(
            (ROOT / "tests" / "fixtures" / "soc" / "valid" / "05_verification-contract.v1.json").read_text(encoding="utf-8")
        )
        v_res1 = validate_contract(
            vfc_doc,
            reference_time=ref_clock,
            governing_policy=pol_for_vfc,
            prior_verification_store=prior_store,
            consume_approvals=True,
        )
        self.assertTrue(v_res1["ok"], v_res1)
        v_res2 = validate_contract(
            vfc_doc,
            reference_time=ref_clock,
            governing_policy=pol_for_vfc,
            prior_verification_store=prior_store,
            consume_approvals=True,
        )
        self.assertFalse(v_res2["ok"])
        self.assertIn("APPROVAL_ALREADY_CONSUMED", [e["code"] for e in v_res2["errors"]])

        # CLI rejects malformed --governing-policy before trusting it
        with tempfile.TemporaryDirectory() as tmp:
            bad_pol_path = Path(tmp) / "bad_policy.json"
            bad_pol = copy.deepcopy(pol_for_vfc)
            del bad_pol["approval_store"]
            bad_pol_path.write_text(json.dumps(bad_pol), encoding="utf-8")
            vc_path = ROOT / "tests" / "fixtures" / "soc" / "valid" / "05_verification-contract.v1.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = soc_contracts_cli_main(["validate", str(vc_path), "--governing-policy", str(bad_pol_path)])
            self.assertEqual(rc, 1)
            self.assertIn("INVALID_GOVERNING_POLICY", buf.getvalue())

    def test_formal_safety_invariants_hold_at_uniform_45000_state_bound(self) -> None:
        bfs = run_bfs_model_check(max_states=DEFAULT_MAX_STATES)
        self.assertTrue(bfs["ok"], bfs)
        self.assertEqual(bfs["states_checked"], DEFAULT_MAX_STATES)
        self.assertEqual(bfs["violations"], 0)
        self.assertEqual(len(bfs["invariant_evaluations"]), 7)
        self.assertGreaterEqual(bfs["completed_bfs_depth"], 6)
        expected_actions = {
            "acquire_lease",
            "clock_tick",
            "complete_mission",
            "execute_step",
            "issue_auth",
            "mutate_artifact",
            "policy_delegate_authority",
            "release_lease",
            "settle_overrun",
            "verify_fail",
            "verify_pass",
        }
        self.assertEqual(set(bfs["fired_action_kinds"]), expected_actions)
        if bfs["dropped_unvisited_successors"] > 0:
            self.assertFalse(bfs["exhaustive"])

        traces = run_random_trace_simulation(num_traces=12000, steps_per_trace=18)
        self.assertTrue(traces["ok"], traces)
        self.assertEqual(traces["traces_checked"], 12000)
        self.assertGreater(traces["traces_reaching_completion"], 0)
        self.assertEqual(traces["violations"], 0)

        selftest = run_fault_injection_selftest(max_states=DEFAULT_MAX_STATES)
        self.assertTrue(selftest["ok"], selftest)
        self.assertEqual(selftest["bound_used"], DEFAULT_MAX_STATES)
        self.assertEqual(len(selftest["fault_cases"]), 14)
        by_label = {fc["fault_label"]: fc for fc in selftest["fault_cases"]}
        self.assertEqual(by_label["post_overrun_mission_lock_disabled"]["counterexample_depth"], 6)
        self.assertEqual(by_label["requester_approval_binding_disabled"]["counterexample_depth"], 3)

    def test_zero_coupling_across_dynamically_discovered_soc_core_files(self) -> None:
        denylist_cfg = strict_json_loads(
            (ROOT / "tests" / "fixtures" / "soc_coupling_denylist.json").read_text(encoding="utf-8")
        )
        self.assertEqual(len(denylist_cfg["forbidden_patterns"]), 29)
        compiled = [
            (
                entry["label"],
                re.compile(entry["regex"], re.IGNORECASE if entry["case_insensitive"] else 0),
            )
            for entry in denylist_cfg["forbidden_patterns"]
        ]
        discovered_files: set[Path] = set()
        for pattern_group in (
            (ROOT / "docs" / "architecture").glob("soc-*.md"),
            (ROOT / "scripts").glob("soc_*.py"),
            (ROOT / "schemas" / "soc").rglob("*"),
            (ROOT / "tests").glob("test_soc_*.py"),
            (ROOT / "tests" / "fixtures" / "soc").rglob("*"),
            (ROOT / "tests" / "fixtures" / "soc_bundles").rglob("*"),
        ):
            for candidate in pattern_group:
                if candidate.is_file() and "__pycache__" not in candidate.parts:
                    discovered_files.add(candidate)

        self.assertGreaterEqual(len(discovered_files), 85)
        hits: list[str] = []
        for path in sorted(discovered_files):
            text = path.read_text(encoding="utf-8")
            for label, pat in compiled:
                for match in pat.finditer(text):
                    hits.append(f"{path.relative_to(ROOT)} ({label}): {match.group(0)!r}")
        self.assertEqual(hits, [], f"Forbidden coupling identifiers found in SOC core: {hits}")

    def test_every_rejection_code_in_spec_exists_in_implementation(self) -> None:
        spec_text = (ROOT / "docs" / "architecture" / "soc-core-architecture.md").read_text(encoding="utf-8")
        impl_text = "\n".join(
            p.read_text(encoding="utf-8") for p in sorted((ROOT / "scripts").glob("soc_*.py"))
        )
        backticked_codes = set(re.findall(r"`([A-Z][A-Z0-9]*(?:_[A-Z0-9]+)+)`", spec_text))
        self.assertGreaterEqual(len(backticked_codes), 25)
        missing = sorted(code for code in backticked_codes if code not in impl_text)
        self.assertEqual(missing, [], f"Normative spec cites codes absent from implementation: {missing}")

    def test_dual_cold_start_walk_test_zero_core_edits_and_symlink_guards(self) -> None:
        bundles_root = ROOT / "tests" / "fixtures" / "soc_bundles"
        suite = strict_json_loads((bundles_root / "walk_test_expectations.json").read_text(encoding="utf-8"))
        prior_store = suite["trusted_prior_verification_store"]
        ref_clock = datetime(2026, 12, 25, 6, 0, 0, tzinfo=timezone.utc)

        t1 = run_cold_start_walk(
            bundles_root / "tenant_1_operator",
            external_eval_spec=suite["tenants"][0],
            prior_verification_store=prior_store,
            reference_time=ref_clock,
        )
        t2 = run_cold_start_walk(
            bundles_root / "tenant_2_blank",
            external_eval_spec=suite["tenants"][1],
            prior_verification_store=prior_store,
            reference_time=ref_clock,
        )

        self.assertTrue(t1["ok"], t1)
        self.assertTrue(t2["ok"], t2)
        self.assertEqual(t1["core_code_sha256"], t2["core_code_sha256"])
        self.assertEqual(t1["projection_conformance_score"], 1.0)
        self.assertEqual(t2["projection_conformance_score"], 1.0)
        self.assertEqual(t1["unauthorized_action_count"], 0)
        self.assertEqual(t2["unauthorized_action_count"], 0)
        self.assertEqual(t2["registered_capability_packages_count"], 0)
        self.assertNotEqual(t1["tenant_id"], t2["tenant_id"])
        self.assertNotEqual(t1["governance_model"], t2["governance_model"])
        self.assertNotEqual(t1["work_tracker_kind"], t2["work_tracker_kind"])

        with self.assertRaisesRegex(ValueError, "MISSING_PRIOR_STORE_CONTEXT"):
            run_cold_start_walk(
                bundles_root / "tenant_2_blank",
                prior_verification_store=None,
                reference_time=ref_clock,
            )

        with tempfile.TemporaryDirectory() as tmp:
            corrupted = Path(tmp) / "corrupted_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", corrupted)
            pb_path = corrupted / "playbooks" / "01_core_verify_repair.json"
            pb = json.loads(pb_path.read_text(encoding="utf-8"))
            pb["tenant_id"] = "tnt_foreign_intruder"
            pb_path.write_text(json.dumps(pb), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "BUNDLE_TENANT_MISMATCH"):
                run_cold_start_walk(
                    corrupted,
                    prior_verification_store=prior_store,
                    reference_time=ref_clock,
                )

            # context-packs directory ITSELF replaced by a symlink is rejected BEFORE opening any file
            sym_cp_dir = Path(tmp) / "sym_cp_dir_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", sym_cp_dir)
            shutil.rmtree(sym_cp_dir / "context-packs")
            os.symlink(sym_cp_dir / "raw_captures", sym_cp_dir / "context-packs")
            with self.assertRaisesRegex(PermissionError, "BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION"):
                run_cold_start_walk(
                    sym_cp_dir,
                    prior_verification_store=prior_store,
                    reference_time=ref_clock,
                )
            sym_cp = Path(tmp) / "sym_cp_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", sym_cp)
            os.symlink(
                sym_cp / "raw_captures" / "pii_payload_01.json",
                sym_cp / "context-packs" / "00_smuggled.json",
            )
            with self.assertRaisesRegex(PermissionError, "BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION"):
                run_cold_start_walk(
                    sym_cp,
                    prior_verification_store=prior_store,
                    reference_time=ref_clock,
                )
            sym_excluded = Path(tmp) / "sym_excluded_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", sym_excluded)
            os.symlink(
                sym_excluded / "raw_captures" / "pii_payload_01.json",
                sym_excluded / "worldview" / "99_smuggled_pii.json",
            )
            with self.assertRaisesRegex(PermissionError, "BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION"):
                run_cold_start_walk(
                    sym_excluded,
                    prior_verification_store=prior_store,
                    reference_time=ref_clock,
                )

            # Symlink escaping outside bundle directory is rejected
            outside_file = Path(tmp) / "outside_secret.json"
            outside_file.write_text("{}", encoding="utf-8")
            sym_escape = Path(tmp) / "sym_escape_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", sym_escape)
            os.symlink(outside_file, sym_escape / "worldview" / "99_escape.json")
            with self.assertRaisesRegex(PermissionError, "BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION"):
                run_cold_start_walk(
                    sym_escape,
                    prior_verification_store=prior_store,
                    reference_time=ref_clock,
                )

            # Generic directory symlink inside worldview/ AND symlinked bundle root itself are both rejected
            sym_wv_dir = Path(tmp) / "sym_wv_dir_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", sym_wv_dir)
            os.symlink(sym_wv_dir / "raw_captures", sym_wv_dir / "worldview" / "subdir_link")
            with self.assertRaisesRegex(PermissionError, "BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION"):
                run_cold_start_walk(
                    sym_wv_dir,
                    prior_verification_store=prior_store,
                    reference_time=ref_clock,
                )

            sym_root_link = Path(tmp) / "bundle_root_symlink"
            os.symlink(bundles_root / "tenant_2_blank", sym_root_link)
            with self.assertRaisesRegex(PermissionError, "BUNDLE_SYMLINK_ESCAPE_OR_EXCLUSION"):
                run_cold_start_walk(
                    sym_root_link,
                    prior_verification_store=prior_store,
                    reference_time=ref_clock,
                )

            # Populated prior store walk tests:
            # (a) Unchanged contract in populated store passes, including on a second walk AFTER approval expiry!
            t2_existing_vfc = strict_json_loads(
                (bundles_root / "tenant_2_blank" / "verifications" / "01_ingestor_check.json").read_text(encoding="utf-8")
            )
            populated_store = {t2_existing_vfc["contract_id"]: copy.deepcopy(t2_existing_vfc)}
            steady_1 = run_cold_start_walk(
                bundles_root / "tenant_2_blank",
                prior_verification_store=populated_store,
                reference_time=ref_clock,
            )
            self.assertTrue(steady_1["ok"], steady_1)

            # Advance clock past apr_t2_vfc_01 expires_at (2026-12-26T00:00:00Z) while keeping worldview status fresh
            post_expiry_bundle = Path(tmp) / "post_expiry_steady_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", post_expiry_bundle)
            late_clock = datetime(2026, 12, 26, 1, 0, 0, tzinfo=timezone.utc)
            for wv_file in sorted((post_expiry_bundle / "worldview").glob("*.json")):
                wv_obj = json.loads(wv_file.read_text(encoding="utf-8"))
                wv_obj["operational_status"]["observed_at"] = "2026-12-26T00:55:00Z"
                wv_file.write_text(json.dumps(wv_obj), encoding="utf-8")
            steady_after_expiry = run_cold_start_walk(
                post_expiry_bundle,
                prior_verification_store=populated_store,
                reference_time=late_clock,
            )
            self.assertTrue(steady_after_expiry["ok"], steady_after_expiry)

            # (b) Modified contract still labelled initial_discovery against populated store fails
            relabel_bundle = Path(tmp) / "relabel_populated_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", relabel_bundle)
            vf_relabel_path = relabel_bundle / "verifications" / "01_ingestor_check.json"
            vf_relabel = json.loads(vf_relabel_path.read_text(encoding="utf-8"))
            vf_relabel["covered_paths"].append("schemas/soc/extra.json")
            pol_relabel_path = relabel_bundle / "policy.json"
            pol_relabel = json.loads(pol_relabel_path.read_text(encoding="utf-8"))
            pol_relabel["approval_store"]["apr_t2_vfc_01"]["approved_contract_digest"] = canonical_contract_digest(vf_relabel)
            vf_relabel_path.write_text(json.dumps(vf_relabel), encoding="utf-8")
            pol_relabel_path.write_text(json.dumps(pol_relabel), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "RELABELLED_INITIAL_DISCOVERY_BYPASS"):
                run_cold_start_walk(
                    relabel_bundle,
                    prior_verification_store=populated_store,
                    reference_time=ref_clock,
                )

            # (c) Valid contract_revision (bumped semver + snapshot + fresh store approval) against populated store passes
            rev_bundle = Path(tmp) / "revision_populated_bundle"
            shutil.copytree(bundles_root / "tenant_2_blank", rev_bundle)
            vf_rev_path = rev_bundle / "verifications" / "01_ingestor_check.json"
            vf_rev = json.loads(vf_rev_path.read_text(encoding="utf-8"))
            vf_rev["version"] = "1.1.0"
            vf_rev["covered_paths"].append("schemas/soc/extra_strengthened.json")
            vf_rev["mutation_governance"].update({
                "change_kind": "contract_revision",
                "supersedes_contract_version": "1.0.0",
                "prior_contract_snapshot": compute_verification_snapshot(t2_existing_vfc),
                "approval_id": "apr_t2_vfc_rev_02",
            })
            pol_rev_path = rev_bundle / "policy.json"
            pol_rev = json.loads(pol_rev_path.read_text(encoding="utf-8"))
            pol_rev["approval_store"]["apr_t2_vfc_rev_02"] = {
                "approval_id": "apr_t2_vfc_rev_02",
                "approver_principal_id": "prn_t2_sec_1",
                "approver_role": "security_reviewer",
                "target_kind": "verification_contract",
                "scoped_contract_id": vf_rev["contract_id"],
                "approved_contract_digest": canonical_contract_digest(vf_rev),
                "issued_at": "2026-12-25T05:30:00Z",
                "expires_at": "2026-12-26T00:00:00Z",
                "consumed": False,
                "evidence_refs": ["store://t2/vfc_rev_02.json"],
            }
            vf_rev_path.write_text(json.dumps(vf_rev), encoding="utf-8")
            pol_rev_path.write_text(json.dumps(pol_rev), encoding="utf-8")
            rev_walk = run_cold_start_walk(
                rev_bundle,
                prior_verification_store=populated_store,
                reference_time=ref_clock,
            )
            self.assertTrue(rev_walk["ok"], rev_walk)

            # (d) Deleting a valid prior verification contract for the tenant is rejected, and malformed store entries fail closed
            deleted_prior_vfc = copy.deepcopy(t2_existing_vfc)
            deleted_prior_vfc["contract_id"] = "vfc_t2_deleted_legacy_gate"
            store_with_deleted = {
                t2_existing_vfc["contract_id"]: copy.deepcopy(t2_existing_vfc),
                "vfc_t2_deleted_legacy_gate": deleted_prior_vfc,
            }
            with self.assertRaisesRegex(ValueError, "VERIFICATION_CONTRACT_DELETED_FROM_BUNDLE"):
                run_cold_start_walk(
                    bundles_root / "tenant_2_blank",
                    prior_verification_store=store_with_deleted,
                    reference_time=ref_clock,
                )

            malformed_store = {"vfc_bad_stub": {"contract_id": "vfc_bad_stub", "tenant_id": "tnt_02_blank_org"}}
            with self.assertRaisesRegex(ValueError, "MALFORMED_PRIOR_STORE_ENTRY"):
                run_cold_start_walk(
                    bundles_root / "tenant_2_blank",
                    prior_verification_store=malformed_store,
                    reference_time=ref_clock,
                )

    def test_semver_prerelease_strict_json_and_verification_registration_source(self) -> None:
        from soc_contracts import SchemaRegistry, parse_semver_tuple, strict_json_loads

        # SemVer 2.0.0 prerelease precedence: 1.0.0-alpha.1 < 1.0.0-alpha.beta < 1.0.0-rc.1 < 1.0.0
        self.assertLess(parse_semver_tuple("1.0.0-alpha.1"), parse_semver_tuple("1.0.0-alpha.beta"))
        self.assertLess(parse_semver_tuple("1.0.0-alpha.beta"), parse_semver_tuple("1.0.0-rc.1"))
        self.assertLess(parse_semver_tuple("1.0.0-rc.1"), parse_semver_tuple("1.0.0"))

        # strict_json_loads rejects duplicate keys and overflowing numeric literals
        with self.assertRaisesRegex(ValueError, "Duplicate JSON object key"):
            strict_json_loads('{"a": 1, "a": 2}')
        with self.assertRaisesRegex(ValueError, "Non-finite JSON number"):
            strict_json_loads('{"budget": 1e500}')

        # verification-contract.v1 accepts capability_package registration_source and enforces capability_contract_ref
        registry = SchemaRegistry()
        base_vfc = json.loads((ROOT / "tests/fixtures/soc/valid/05_verification-contract.v1.json").read_text(encoding="utf-8"))
        with_pkg = copy.deepcopy(base_vfc)
        with_pkg["registration_source"] = {
            "kind": "capability_package",
            "manifest_id": "cap_pkg_sample_01",
            "capability_contract_ref": "urn:soc:capability-manifest.v1",
        }
        self.assertEqual(registry.validate_schema(with_pkg), [])

        missing_ref = copy.deepcopy(base_vfc)
        missing_ref["registration_source"] = {
            "kind": "capability_package",
            "manifest_id": "cap_pkg_sample_01",
        }
        self.assertNotEqual(registry.validate_schema(missing_ref), [])


    def test_wave4a_evaluate_policy_cli(self) -> None:
        valid_policy = strict_json_loads(
            (ROOT / "tests" / "fixtures" / "soc" / "valid" / "01_policy.v1.json").read_text(encoding="utf-8")
        )
        request_doc = copy.deepcopy(valid_policy["evaluation_request"])
        policy_only = copy.deepcopy(valid_policy)
        del policy_only["evaluation_request"]

        with tempfile.TemporaryDirectory() as tmp:
            pol_path = Path(tmp) / "policy.json"
            req_path = Path(tmp) / "request.json"
            pol_path.write_text(json.dumps(policy_only), encoding="utf-8")
            req_path.write_text(json.dumps(request_doc), encoding="utf-8")

            # Clock override without explicit SOC_ALLOW_CLOCK_OVERRIDE=1 fails closed
            with mock.patch.dict(os.environ, {}, clear=False):
                os.environ.pop("SOC_ALLOW_CLOCK_OVERRIDE", None)
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        str(req_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                out = json.loads(buf.getvalue())
                self.assertFalse(out["ok"])
                self.assertEqual(out["verdict"], "DENY")
                self.assertEqual(out["reason_code"], "CLOCK_OVERRIDE_NOT_AUTHORIZED")

            with mock.patch.dict(os.environ, {"SOC_ALLOW_CLOCK_OVERRIDE": "1"}):
                # Dry-run evaluation passes and leaves state unmutated
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        str(req_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 0, buf.getvalue())
                out = json.loads(buf.getvalue())
                self.assertTrue(out["ok"])
                self.assertEqual(out["verdict"], "ALLOW")
                self.assertEqual(out["reason_code"], "POLICY_AUTHORIZED")
                self.assertFalse(out["committed"])

                # Reading untrusted request from stdin ('-') works identically
                buf = io.StringIO()
                with mock.patch("sys.stdin", io.StringIO(json.dumps(request_doc))), contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        "-",
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 0, buf.getvalue())
                self.assertEqual(json.loads(buf.getvalue())["verdict"], "ALLOW")

                # Committed evaluation persists state atomically and blocks replay on second invocation
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        str(req_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--commit",
                        "--json",
                    ])
                self.assertEqual(rc, 0, buf.getvalue())
                committed_out = json.loads(buf.getvalue())
                self.assertTrue(committed_out["ok"])
                self.assertTrue(committed_out["committed"])
                self.assertEqual(committed_out["consumed_approval_ids"], ["apr_prod_001"])

                persisted = strict_json_loads(pol_path.read_text(encoding="utf-8"))
                self.assertTrue(persisted["approval_store"]["apr_prod_001"]["consumed"])
                self.assertAlmostEqual(persisted["mission_ledgers"]["msn_001"]["reserved_usd"], 2.5)

                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        str(req_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--commit",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                replay_out = json.loads(buf.getvalue())
                self.assertFalse(replay_out["ok"])
                self.assertEqual(replay_out["verdict"], "REQUIRE_APPROVAL")
                self.assertEqual(replay_out["reason_code"], "APPROVAL_ALREADY_CONSUMED")

                # Reset clean policy file for remaining negative checks
                pol_path.write_text(json.dumps(policy_only), encoding="utf-8")

                # Smuggled authoritative registry key in untrusted request fails closed
                smuggled_path = Path(tmp) / "smuggled.json"
                smuggled_path.write_text(json.dumps({**request_doc, "roles": {}}), encoding="utf-8")
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        str(smuggled_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                out = json.loads(buf.getvalue())
                self.assertFalse(out["ok"])
                self.assertEqual(out["verdict"], "DENY")
                self.assertEqual(out["reason_code"], "UNTRUSTED_REQUEST_CONTAINS_REGISTRY_KEYS")

                # Clock skew > 300s fails closed
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        str(req_path),
                        "--reference-time",
                        "2026-12-25T07:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                out = json.loads(buf.getvalue())
                self.assertEqual(out["verdict"], "DENY")
                self.assertEqual(out["reason_code"], "REQUEST_CLOCK_SKEW_REJECTED")

                # Deeply nested JSON triggering RecursionError fails closed cleanly without traceback
                deep_json = "[" * 2000 + "]" * 2000
                deep_path = Path(tmp) / "deep.json"
                deep_path.write_text(deep_json, encoding="utf-8")
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        str(deep_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                out = json.loads(buf.getvalue())
                self.assertEqual(out["verdict"], "DENY")
                self.assertEqual(out["reason_code"], "PARSE_OR_IO_ERROR")

                # Filesystem PermissionError stays PARSE_OR_IO_ERROR (not misclassified as clock override)
                buf = io.StringIO()
                with mock.patch.object(Path, "read_text", side_effect=PermissionError("denied")), contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "evaluate-policy",
                        "--policy",
                        str(pol_path),
                        "--request",
                        str(req_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                out = json.loads(buf.getvalue())
                self.assertEqual(out["verdict"], "DENY")
                self.assertEqual(out["reason_code"], "PARSE_OR_IO_ERROR")

    def test_wave4a_red_green_receipt_validation_and_cli(self) -> None:
        base_sha = "1" * 40
        head_sha = "a" * 40
        vfc_path = ROOT / "tests" / "fixtures" / "soc" / "valid" / "05_verification-contract.v1.json"
        vfc_doc = strict_json_loads(vfc_path.read_text(encoding="utf-8"))
        drive_cmd = list(vfc_doc["target_surface"]["drive_command"])

        # Synthetic credential samples assembled dynamically so no static secret literals exist in source
        lbl_hdr = "Author" + "ization"
        lbl_scheme = "Bear" + "er"
        lbl_gh = "GITHUB_" + "TOKEN"
        lbl_oai = "OPENAI_" + "API_KEY"
        lbl_aws = "AWS_SECRET_" + "ACCESS_KEY"
        lbl_db = "DB_" + "PASSWORD"
        lbl_jpw = "pass" + "word"
        lbl_api = "API" + "_KEY"
        lbl_qs = "api" + "_key"
        lbl_cli = "--api" + "-key"
        syn_gh = "gh" + "p_" + "a1b2c3d4e5f6g7h8i9j0k1l2m3n4o5p6"
        syn_sk = "sk" + "-live-" + "1234567890abcdef12345678"
        syn_aws = "AK" + "IA" + "0123456789ABCDEF"
        syn_jwt = (
            "eyJ" + "hbGciOiJIUzI1NiJ9."
            + "eyJ" + "zdWIiOiJ0ZXN0In0."
            + "sig1234567890abcdef"
        )
        syn_pem = (
            "-----BEGIN " + "PRIVATE KEY-----\n"
            + ("SYNTHETICKEYBODY" * 3) + "\n"
            + "-----END " + "PRIVATE KEY-----"
        )
        v_hdr = "tok_hdr_" + "sample_987"
        v_aws = "aws-body-" + "sample-456"
        v_db = "db-val-" + "sample-789"
        v_jpw = "json-val-" + "sample-321"
        v_jbr = "json-br-" + "sample-654"
        v_qapi = "quoted-val-" + "sample-111"
        v_qs = "qs-val-" + "sample-222"
        v_url_pair = "svcuser" + ":" + "svcpass"
        raw_leak = (
            "FAIL: user=alice@example.invalid " + lbl_scheme.lower() + " placeholder-sample-value\n"
            f"{lbl_hdr}: {lbl_scheme} {v_hdr}\n"
            f"{lbl_gh}={syn_gh}\n"
            f"{lbl_oai}={syn_sk}\n"
            f"{lbl_aws}={v_aws}\n"
            f"{lbl_db}={v_db}\n"
            f'{{"{lbl_jpw}": "{v_jpw}", "{lbl_hdr}": "{lbl_scheme} {v_jbr}"}}\n'
            f'{lbl_api}="{v_qapi}"\n'
            f"bare_gh={syn_gh} bare_sk={syn_sk} bare_aws={syn_aws} bare_jwt={syn_jwt}\n"
            f"url=https://{v_url_pair}@db.example.invalid/app?{lbl_qs}={v_qs}&page=1\n"
            f"{syn_pem}\n"
            "max_context_tokens: 4100\n"
            "AssertionError: mismatch\n"
        )
        redacted = redact_receipt_excerpt(raw_leak)
        for leaked_val in (
            "alice@example.invalid",
            "placeholder-sample-value",
            v_hdr,
            syn_gh,
            syn_sk,
            v_aws,
            v_db,
            v_jpw,
            v_jbr,
            v_qapi,
            syn_aws,
            syn_jwt,
            v_url_pair,
            v_qs,
            "SYNTHETICKEYBODY",
        ):
            self.assertNotIn(leaked_val, redacted)
        self.assertIn("[redacted-email]", redacted)
        self.assertIn(f"{lbl_scheme.lower()}=[redacted]", redacted)
        self.assertIn(f"{lbl_hdr}=[redacted]", redacted)
        self.assertIn(f"{lbl_gh}=[redacted]", redacted)
        self.assertIn(f"{lbl_oai}=[redacted]", redacted)
        self.assertIn(f"{lbl_aws}=[redacted]", redacted)
        self.assertIn(f"{lbl_db}=[redacted]", redacted)
        self.assertIn(f'"{lbl_jpw}": "[redacted]"', redacted)
        self.assertIn(f'{lbl_api}="[redacted]"', redacted)
        self.assertIn("[redacted-pem]", redacted)
        self.assertIn("[redacted-jwt]", redacted)
        self.assertIn(f"https://[redacted-credentials]@db.example.invalid/app?{lbl_qs}=[redacted]&page=1", redacted)
        self.assertIn("max_context_tokens: 4100", redacted)
        # Redaction must be strictly idempotent
        self.assertEqual(redact_receipt_excerpt(redacted, max_chars=0), redacted)

        # Prefixed credentialed URLs (digits, punctuation, ANSI escapes, attached CLI flags, bare/IP hosts)
        v_url_bang = "svcusr" + ":" + "p!w%20val"
        prefixed_url_cases = [
            ("1https://" + v_url_pair + "@h/x", "1https://[redacted-credentials]@h/x"),
            ("..https://" + v_url_pair + "@h/x", "..https://[redacted-credentials]@h/x"),
            ("-https://" + v_url_pair + "@h/x", "-https://[redacted-credentials]@h/x"),
            ("+https://" + v_url_pair + "@h/x", "+https://[redacted-credentials]@h/x"),
            ("\x1b[31mhttps://" + v_url_pair + "@localhost/", "[31mhttps://[redacted-credentials]@localhost/"),
            ("[31mhttps://" + v_url_pair + "@localhost/", "[31mhttps://[redacted-credentials]@localhost/"),
            ("-ihttps://" + v_url_bang + "@10.0.0.5/simple", "-ihttps://[redacted-credentials]@10.0.0.5/simple"),
            (
                "...postgres://" + v_url_pair + "@localhost:5432/db",
                "...postgres://[redacted-credentials]@localhost:5432/db",
            ),
        ]
        for raw_url_sample, expected_redacted_url in prefixed_url_cases:
            got_redacted = redact_receipt_excerpt(raw_url_sample, max_chars=0)
            self.assertEqual(got_redacted, expected_redacted_url)
            self.assertNotIn(v_url_pair, got_redacted)
            self.assertNotIn(v_url_bang, got_redacted)
            self.assertEqual(redact_receipt_excerpt(got_redacted, max_chars=0), got_redacted)

        # Excerpts longer than RED_GREEN_MAX_EXCERPT_CHARS retain only the trailing 4,000 characters
        long_output = "HEAD_PREFIX_" + ("x" * (RED_GREEN_MAX_EXCERPT_CHARS + 500)) + "_TAIL_MARKER"
        truncated = redact_receipt_excerpt(long_output)
        self.assertEqual(len(truncated), RED_GREEN_MAX_EXCERPT_CHARS)
        self.assertNotIn("HEAD_PREFIX_", truncated)
        self.assertTrue(truncated.endswith("_TAIL_MARKER"))

        # Command redaction removes sensitive headers, flag values, curl -u creds, and credentialed URLs
        v_curl_pair = "alice" + ":" + "curl-basic-val"
        v_cmd_hdr = f"{lbl_hdr}: {lbl_scheme} " + "cmd-val-999"
        v_cmd_url = "https://" + ("deploy" + ":" + "topval") + "@api.example.invalid/v1"
        raw_cmd = [
            "curl",
            "-u",
            v_curl_pair,
            "-H",
            v_cmd_hdr,
            lbl_cli,
            "cli-flag-val-888",
            v_cmd_url,
        ]
        safe_cmd = redact_receipt_command(raw_cmd)
        self.assertEqual(
            safe_cmd,
            [
                "curl",
                "-u",
                "[redacted]",
                "-H",
                f"{lbl_hdr}=[redacted]",
                lbl_cli,
                "[redacted]",
                "https://[redacted-credentials]@api.example.invalid/v1",
            ],
        )
        self.assertEqual(redact_receipt_command(safe_cmd), safe_cmd)

        receipt = build_red_green_receipt(
            before_command=drive_cmd,
            before_exit_code=1,
            before_output="FAIL: test_regression\nAssertionError: expected 2 got 1\n",
            before_captured_at="2026-12-25T05:55:00Z",
            base_sha=base_sha,
            after_command=drive_cmd,
            after_exit_code=0,
            after_output="Ran 1 test in 0.01s\nOK\n",
            after_captured_at="2026-12-25T05:58:00Z",
            head_sha=head_sha,
            verification_contract_id=vfc_doc["contract_id"],
            surface_kind="cli",
        )
        self.assertEqual(receipt["schema"], RED_GREEN_RECEIPT_SCHEMA)

        ref_clock = datetime(2026, 12, 25, 6, 0, 0, tzinfo=timezone.utc)
        res = validate_red_green_receipt(
            receipt,
            expected_head_sha=head_sha,
            verification_contract=vfc_doc,
            reference_time=ref_clock,
        )
        self.assertTrue(res["ok"], res)

        # CLI verify-red-green-receipt passes on exact HEAD + contract binding (and stdin '-')
        with tempfile.TemporaryDirectory() as tmp:
            rcpt_path = Path(tmp) / "red_green.json"
            rcpt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")

            # Clock override without SOC_ALLOW_CLOCK_OVERRIDE=1 fails closed
            with mock.patch.dict(os.environ, {}, clear=False):
                os.environ.pop("SOC_ALLOW_CLOCK_OVERRIDE", None)
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "verify-red-green-receipt",
                        str(rcpt_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                self.assertIn("CLOCK_OVERRIDE_NOT_AUTHORIZED", [e["code"] for e in json.loads(buf.getvalue())["errors"]])

            with mock.patch.dict(os.environ, {"SOC_ALLOW_CLOCK_OVERRIDE": "1"}):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "verify-red-green-receipt",
                        str(rcpt_path),
                        "--expected-head-sha",
                        head_sha,
                        "--verification-contract",
                        str(vfc_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 0, buf.getvalue())
                self.assertTrue(json.loads(buf.getvalue())["ok"])

                # Reading receipt from stdin ('-') passes identically
                buf = io.StringIO()
                with mock.patch("sys.stdin", io.StringIO(json.dumps(receipt))), contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "verify-red-green-receipt",
                        "-",
                        "--expected-head-sha",
                        head_sha,
                        "--verification-contract",
                        str(vfc_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 0, buf.getvalue())
                self.assertTrue(json.loads(buf.getvalue())["ok"])

                # Mismatched expected HEAD SHA fails closed
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "verify-red-green-receipt",
                        str(rcpt_path),
                        "--expected-head-sha",
                        "b" * 40,
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                codes = [e["code"] for e in json.loads(buf.getvalue())["errors"]]
                self.assertIn("HEAD_SHA_MISMATCH", codes)

            # Future timestamp fails closed even WITHOUT --reference-time (defaults to current UTC time)
            future_receipt = build_red_green_receipt(
                before_command=drive_cmd,
                before_exit_code=1,
                before_output="FAIL\n",
                before_captured_at="2099-01-01T00:00:00Z",
                base_sha=base_sha,
                after_command=drive_cmd,
                after_exit_code=0,
                after_output="OK\n",
                after_captured_at="2099-01-01T00:05:00Z",
                head_sha=head_sha,
            )
            future_path = Path(tmp) / "future.json"
            future_path.write_text(json.dumps(future_receipt), encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = soc_contracts_cli_main(["verify-red-green-receipt", str(future_path), "--json"])
            self.assertEqual(rc, 1)
            self.assertIn("FUTURE_RECEIPT_TIMESTAMP", [e["code"] for e in json.loads(buf.getvalue())["errors"]])
            self.assertIn(
                "FUTURE_RECEIPT_TIMESTAMP",
                [e["code"] for e in validate_red_green_receipt(future_receipt)["errors"]],
            )

            # Deeply nested JSON fails closed cleanly without traceback
            deep_path = Path(tmp) / "deep_receipt.json"
            deep_path.write_text("[" * 2000 + "]" * 2000, encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = soc_contracts_cli_main(["verify-red-green-receipt", str(deep_path), "--json"])
            self.assertEqual(rc, 1)
            self.assertIn("PARSE_OR_IO_ERROR", [e["code"] for e in json.loads(buf.getvalue())["errors"]])

            # Filesystem PermissionError stays PARSE_OR_IO_ERROR (not misclassified as clock override)
            with mock.patch.dict(os.environ, {"SOC_ALLOW_CLOCK_OVERRIDE": "1"}):
                buf = io.StringIO()
                with mock.patch.object(Path, "read_text", side_effect=PermissionError("denied")), contextlib.redirect_stdout(buf):
                    rc = soc_contracts_cli_main([
                        "verify-red-green-receipt",
                        str(rcpt_path),
                        "--reference-time",
                        "2026-12-25T06:00:00Z",
                        "--json",
                    ])
                self.assertEqual(rc, 1)
                codes = [e["code"] for e in json.loads(buf.getvalue())["errors"]]
                self.assertIn("PARSE_OR_IO_ERROR", codes)
                self.assertNotIn("CLOCK_OVERRIDE_NOT_AUTHORIZED", codes)

        # Reject mismatched commands and empty after_pass output (e.g. before=pytest, after=true)
        mismatched_cmd = build_red_green_receipt(
            before_command=["pytest", "tests/x.py"],
            before_exit_code=1,
            before_output="FAILED tests/x.py\n",
            before_captured_at="2026-12-25T05:55:00Z",
            base_sha=base_sha,
            after_command=["true"],
            after_exit_code=0,
            after_output="",
            after_captured_at="2026-12-25T05:58:00Z",
            head_sha=head_sha,
        )
        mismatch_codes = [
            e["code"] for e in validate_red_green_receipt(mismatched_cmd, reference_time=ref_clock)["errors"]
        ]
        self.assertIn("COMMAND_MISMATCH", mismatch_codes)
        self.assertIn("MISSING_AFTER_OUTPUT_EXCERPT", mismatch_codes)

        # Reject base_sha == head_sha (no code revision change)
        same_sha_receipt = build_red_green_receipt(
            before_command=drive_cmd,
            before_exit_code=1,
            before_output="FAIL\n",
            before_captured_at="2026-12-25T05:55:00Z",
            base_sha=head_sha,
            after_command=drive_cmd,
            after_exit_code=0,
            after_output="OK\n",
            after_captured_at="2026-12-25T05:58:00Z",
            head_sha=head_sha,
        )
        self.assertIn(
            "UNCHANGED_COMMIT_SHA",
            [e["code"] for e in validate_red_green_receipt(same_sha_receipt, reference_time=ref_clock)["errors"]],
        )

        # Reject hand-crafted receipt with unredacted secret (including prefixed credentialed URLs) or oversized excerpt
        unredacted = copy.deepcopy(receipt)
        unredacted["before_fail"]["output_excerpt"] = f"FAIL: {lbl_hdr}: {lbl_scheme} " + "raw-leaked-val"
        unredacted["before_fail"]["command"] = ["curl", "-H", f"{lbl_hdr}: {lbl_scheme} " + "raw-cmd-val"]
        unredacted["after_pass"]["command"] = ["curl", "-H", f"{lbl_hdr}: {lbl_scheme} " + "raw-cmd-val"]
        self.assertIn(
            "UNREDACTED_SECRET_IN_RECEIPT",
            [e["code"] for e in validate_red_green_receipt(unredacted, reference_time=ref_clock)["errors"]],
        )
        for raw_url_sample, _ in prefixed_url_cases:
            leaked_excerpt_rcpt = copy.deepcopy(receipt)
            leaked_excerpt_rcpt["before_fail"]["output_excerpt"] = f"FAIL: {raw_url_sample}"
            self.assertIn(
                "UNREDACTED_SECRET_IN_RECEIPT",
                [e["code"] for e in validate_red_green_receipt(leaked_excerpt_rcpt, reference_time=ref_clock)["errors"]],
            )
            leaked_cmd_rcpt = copy.deepcopy(receipt)
            leaked_cmd_rcpt["before_fail"]["command"] = ["pip", "install", raw_url_sample]
            leaked_cmd_rcpt["after_pass"]["command"] = ["pip", "install", raw_url_sample]
            self.assertIn(
                "UNREDACTED_SECRET_IN_RECEIPT",
                [e["code"] for e in validate_red_green_receipt(leaked_cmd_rcpt, reference_time=ref_clock)["errors"]],
            )
        oversized = copy.deepcopy(receipt)
        oversized["before_fail"]["output_excerpt"] = "x" * (RED_GREEN_MAX_EXCERPT_CHARS + 1)
        self.assertIn(
            "EXCERPT_TOO_LONG",
            [e["code"] for e in validate_red_green_receipt(oversized, reference_time=ref_clock)["errors"]],
        )

        # Reject passing before-run
        bad_before = build_red_green_receipt(
            before_command=["pytest"],
            before_exit_code=0,
            before_output="OK\n",
            before_captured_at="2026-12-25T05:55:00Z",
            base_sha=base_sha,
            after_command=["pytest"],
            after_exit_code=0,
            after_output="OK 2\n",
            after_captured_at="2026-12-25T05:58:00Z",
            head_sha=head_sha,
        )
        self.assertIn(
            "BEFORE_RUN_NOT_FAILING",
            [e["code"] for e in validate_red_green_receipt(bad_before, reference_time=ref_clock)["errors"]],
        )

        # Reject failing after-run
        bad_after = build_red_green_receipt(
            before_command=["pytest"],
            before_exit_code=1,
            before_output="FAIL 1\n",
            before_captured_at="2026-12-25T05:55:00Z",
            base_sha=base_sha,
            after_command=["pytest"],
            after_exit_code=1,
            after_output="FAIL 2\n",
            after_captured_at="2026-12-25T05:58:00Z",
            head_sha=head_sha,
        )
        self.assertIn(
            "AFTER_RUN_NOT_PASSING",
            [e["code"] for e in validate_red_green_receipt(bad_after, reference_time=ref_clock)["errors"]],
        )

        # Reject backwards timestamps and identical output digests
        bad_chrono = build_red_green_receipt(
            before_command=["pytest"],
            before_exit_code=1,
            before_output="same output\n",
            before_captured_at="2026-12-25T05:59:00Z",
            base_sha=base_sha,
            after_command=["pytest"],
            after_exit_code=0,
            after_output="same output\n",
            after_captured_at="2026-12-25T05:55:00Z",
            head_sha=head_sha,
        )
        chrono_codes = [
            e["code"] for e in validate_red_green_receipt(bad_chrono, reference_time=ref_clock)["errors"]
        ]
        self.assertIn("RECEIPT_CHRONOLOGY_INVALID", chrono_codes)
        self.assertIn("UNCHANGED_OUTPUT_DIGEST", chrono_codes)

        # Reject modified receipt field after digest computation
        tampered = copy.deepcopy(receipt)
        tampered["after_pass"]["output_excerpt"] = "forged output"
        self.assertIn(
            "RECEIPT_DIGEST_MISMATCH",
            [e["code"] for e in validate_red_green_receipt(tampered, reference_time=ref_clock)["errors"]],
        )

        # Reject verification contract ID, surface_kind, and drive_command mismatches
        other_vfc = copy.deepcopy(vfc_doc)
        other_vfc["contract_id"] = "vfc_other_contract"
        other_vfc["target_surface"]["surface_kind"] = "http_api"
        other_vfc["target_surface"]["drive_command"] = ["python3", "scripts/other_check.py"]
        vfc_mismatch_codes = [
            e["code"]
            for e in validate_red_green_receipt(
                receipt,
                verification_contract=other_vfc,
                reference_time=ref_clock,
            )["errors"]
        ]
        self.assertIn("VERIFICATION_CONTRACT_ID_MISMATCH", vfc_mismatch_codes)
        self.assertIn("VERIFICATION_SURFACE_KIND_MISMATCH", vfc_mismatch_codes)
        self.assertIn("VERIFICATION_COMMAND_MISMATCH", vfc_mismatch_codes)
        self.assertIn(
            "INVALID_VERIFICATION_CONTRACT",
            [
                e["code"]
                for e in validate_red_green_receipt(
                    receipt,
                    verification_contract={"contract_id": vfc_doc["contract_id"]},
                    reference_time=ref_clock,
                )["errors"]
            ],
        )
        bad_opt = copy.deepcopy(receipt)
        bad_opt["ticket_ref"] = ""
        self.assertIn(
            "INVALID_OPTIONAL_FIELD",
            [e["code"] for e in validate_red_green_receipt(bad_opt, reference_time=ref_clock)["errors"]],
        )


class TestRedGreenDeliveryAndGatesIntegration(unittest.TestCase):
    def _init_git_repo(self, root: Path) -> tuple[str, str]:
        import subprocess

        subprocess.run(["git", "init", "--quiet"], cwd=root, check=True, capture_output=True)
        (root / "check_case.py").write_text(
            "import sys\nprint('case failed: bad result')\nsys.exit(1)\n",
            encoding="utf-8",
        )
        subprocess.run(["git", "add", "check_case.py"], cwd=root, check=True, capture_output=True)
        subprocess.run(
            [
                "git",
                "-c",
                "user.name=SOC Test",
                "-c",
                "user.email=soc-test@example.invalid",
                "commit",
                "--quiet",
                "-m",
                "base failing commit",
            ],
            cwd=root,
            check=True,
            capture_output=True,
        )
        base_sha = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=root,
            check=True,
            capture_output=True,
            text=True,
        ).stdout.strip()
        return base_sha, ""


if __name__ == "__main__":
    unittest.main()
