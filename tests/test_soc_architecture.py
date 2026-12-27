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

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from soc_contracts import (  # noqa: E402
    canonical_contract_digest,
    compute_verification_snapshot,
    evaluate_policy_request,
    evaluate_separated_policy_request,
    main as soc_contracts_cli_main,
    matches_any_exclusion,
    run_fixture_suite,
    settle_mission_reservation,
    strict_json_loads,
    validate_contract,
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


if __name__ == "__main__":
    unittest.main()
