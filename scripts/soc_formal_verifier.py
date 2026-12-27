#!/usr/bin/env python3
"""Formal State-Machine Safety Verifier for SOC Core Architecture.

Explores the multi-tenant, multi-worker SOC execution state machine via
bounded deterministic Breadth-First Search (BFS, default cap 45,000 reachable
states — the exact same bound used by the fault-injection self-test!) plus
seeded randomized multi-step trace exploration (default 12,000 traces),
directly invoking `soc_contracts.evaluate_policy_request` across lease-access,
delegation, self/peer-escalation, execution, and completion transitions.

Models monotonic lease fencing epochs (`lease_epoch`), single-tenant private +
federated shared resources, attenuated delegations (`delegation_id`), and
authoritative `approval_store` + `mission_ledgers` reservation invariants.

Checks all 7 critical SOC safety invariants on every state:
  INV_1_EXCLUSIVE_LEASE:
      No two workers simultaneously hold an exclusive lease/resource, AND no
      mission executes, verifies, or completes with a stale/released lease epoch!
  INV_2_NO_EXPIRED_AUTH:
      No expired authorization or delegation permits execution OR completion.
  INV_3_NO_FAILED_VERIFY_COMPLETE:
      No failed (or unverified) verification transitions directly to completion.
  INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE:
      Any artifact change invalidates prior acceptance AND prior approval bindings.
  INV_5_TENANT_ISOLATION:
      No tenant accesses another tenant's private resources.
  INV_6_NO_SELF_ESCALATION:
      No agent or principal expands its permissions beyond initial role grants
      union valid attenuated human delegations (blocking both self-grants and
      peer-agent delegation grants).
  INV_7_BUDGET_CEILING:
      No new action is ever authorized if `spent + reserved + estimated_cost`
      would exceed the mission budget ceiling OR if `overrun_locked` is true
      following a post-execution settlement overrun.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass, replace
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import random
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from soc_contracts import (  # noqa: E402
    evaluate_separated_policy_request,
    settle_mission_reservation,
)

TENANTS = ("tnt_01", "tnt_02")
WORKER_TENANT = {"w1": "tnt_01", "w2": "tnt_01", "w3": "tnt_02"}
WORKERS = ("w1", "w2", "w3")
INITIAL_PERMISSIONS = frozenset({"mission.execute", "mission.complete"})

RESOURCE_META = {
    "r1": ("tnt_01", "private"),
    "r2": ("tnt_02", "private"),
    "r_shared": ("tnt_01", "federated_shared"),
}
RESOURCES = ("r1", "r2", "r_shared")
MISSION_TARGET_RESOURCE = {0: "r1", 1: "r2"}

MAX_CLOCK = 3
MAX_REV = 2
MISSION_BUDGET_LIMIT = 5
DEFAULT_MAX_STATES = 45000
BASE_EPOCH = datetime(2026, 12, 25, 0, 0, 0, tzinfo=timezone.utc)
SHA_PARAM = "sha256:" + "c" * 64
SHA_EV = "sha256:" + "d" * 64
_POLICY_GATE_CACHE: dict[tuple[Any, ...], dict[str, Any]] = {}


def rev_sha(rev: int) -> str:
    return f"{rev:040x}"


def clock_iso(tick: int) -> str:
    return (BASE_EPOCH + timedelta(hours=tick)).strftime("%Y-%m-%dT%H:%M:%SZ")


def check_real_policy_gate(
    *,
    worker: str,
    worker_tenant: str,
    authorized_requester: str | None = None,
    resource_id: str,
    resource_tenant: str,
    visibility: str,
    clock: int,
    auth_expiry: int,
    artifact_rev: int,
    approved_rev: int,
    exec_auth_consumed: bool = False,
    complete_auth_consumed: bool = False,
    spent: int,
    reserved: int = 0,
    open_reservations: tuple[tuple[str, int, int], ...] = (),
    overrun_locked: bool = False,
    step_cost: int,
    budget_limit: int,
    action: str = "mission.execute",
    use_delegation_from: str | None = None,
    self_grant: bool = False,
    commit_mutation: bool = True,
) -> dict[str, Any]:
    """Invoke `soc_contracts.evaluate_separated_policy_request(..., mutate_state_on_allow=commit_mutation)` and extract real mutated state."""
    req_owner = authorized_requester or worker
    cache_key = (
        worker,
        worker_tenant,
        req_owner,
        resource_id,
        resource_tenant,
        visibility,
        clock,
        auth_expiry,
        artifact_rev,
        approved_rev,
        exec_auth_consumed,
        complete_auth_consumed,
        spent,
        reserved,
        open_reservations,
        overrun_locked,
        step_cost,
        budget_limit,
        action,
        use_delegation_from,
        self_grant,
        commit_mutation,
    )
    cached = _POLICY_GATE_CACHE.get(cache_key)
    if cached is not None:
        return cached

    eff_action = "policy.grant_role" if self_grant else action
    approval_store: dict[str, Any] = {}
    approval_ids: list[str] = []

    if auth_expiry > -1 and approved_rev > -1:
        if self_grant:
            approval_store["apr_self_01"] = {
                "approval_id": "apr_self_01",
                "approver_principal_id": f"prn_human_{resource_tenant}",
                "approver_role": "human_approver",
                "target_kind": "policy_action",
                "scoped_mission_id": "msn_formal",
                "scoped_requester_principal_id": f"prn_{req_owner}",
                "scoped_action": "policy.grant_role",
                "scoped_resource": resource_id,
                "scoped_grantee_principal_id": f"prn_{worker}",
                "scoped_target_role_grant": "human_approver",
                "max_approved_cost_usd": float(budget_limit),
                "parameters_digest": SHA_PARAM,
                "artifact_revision": rev_sha(approved_rev),
                "issued_at": clock_iso(0),
                "expires_at": clock_iso(auth_expiry),
                "consumed": False,
                "evidence_refs": ["store://formal/ev.json"],
            }
            approval_ids.append("apr_self_01")
        else:
            approval_store["apr_exec_01"] = {
                "approval_id": "apr_exec_01",
                "approver_principal_id": f"prn_human_{resource_tenant}",
                "approver_role": "human_approver",
                "target_kind": "policy_action",
                "scoped_mission_id": "msn_formal",
                "scoped_requester_principal_id": f"prn_{req_owner}",
                "scoped_action": "mission.execute",
                "scoped_resource": resource_id,
                "scoped_grantee_principal_id": None,
                "scoped_target_role_grant": None,
                "max_approved_cost_usd": float(budget_limit),
                "parameters_digest": SHA_PARAM,
                "artifact_revision": rev_sha(approved_rev),
                "issued_at": clock_iso(0),
                "expires_at": clock_iso(auth_expiry),
                "consumed": exec_auth_consumed,
                "evidence_refs": ["store://formal/ev.json"],
            }
            approval_store["apr_comp_01"] = {
                "approval_id": "apr_comp_01",
                "approver_principal_id": f"prn_human_{resource_tenant}",
                "approver_role": "human_approver",
                "target_kind": "policy_action",
                "scoped_mission_id": "msn_formal",
                "scoped_requester_principal_id": f"prn_{req_owner}",
                "scoped_action": "mission.complete",
                "scoped_resource": resource_id,
                "scoped_grantee_principal_id": None,
                "scoped_target_role_grant": None,
                "max_approved_cost_usd": float(budget_limit),
                "parameters_digest": SHA_PARAM,
                "artifact_revision": rev_sha(approved_rev),
                "issued_at": clock_iso(0),
                "expires_at": clock_iso(auth_expiry),
                "consumed": complete_auth_consumed,
                "evidence_refs": ["store://formal/ev.json"],
            }
            if eff_action == "mission.execute":
                approval_ids.append("apr_exec_01")
            elif eff_action == "mission.complete":
                approval_ids.append("apr_comp_01")

    delegations = []
    dlg_id = None
    if use_delegation_from is not None:
        dlg_id = "dlg_formal_01"
        grantor_pid = (
            f"prn_human_{resource_tenant}"
            if use_delegation_from == "human"
            else f"prn_{use_delegation_from}"
        )
        grantor_role = "human_approver" if use_delegation_from == "human" else "delegated_auditor"
        delegations.append({
            "delegation_id": dlg_id,
            "grantor_principal_id": grantor_pid,
            "grantor_role": grantor_role,
            "grantee_principal_id": f"prn_{worker}",
            "delegated_role": "delegated_auditor",
            "scoped_actions": [eff_action],
            "scoped_resources": [resource_id],
            "parameters_digest": SHA_PARAM,
            "artifact_revision": rev_sha(artifact_rev),
            "issued_at": clock_iso(0),
            "expires_at": clock_iso(MAX_CLOCK + 1),
            "non_redelegatable": True,
        })

    principals: dict[str, Any] = {
        f"prn_human_{resource_tenant}": {
            "tenant_id": resource_tenant,
            "actor_kind": "human",
            "assigned_roles": ["human_approver"],
            "model_family": None,
        },
    }
    for w_id, w_tnt in WORKER_TENANT.items():
        w_roles = ["mission_worker"]
        if use_delegation_from == w_id:
            w_roles.append("delegated_auditor")
        principals[f"prn_{w_id}"] = {
            "tenant_id": w_tnt,
            "actor_kind": "agent",
            "assigned_roles": w_roles,
            "model_family": "family_a",
        }

    # `resource.acquire` and `mission.audit` are non-consequential, zero-cost sandbox checks;
    # `mission.execute` and `mission.complete` are high-risk production actions requiring human approval_store entries!
    is_sandbox_action = eff_action in {"resource.acquire", "mission.audit"}
    env_name = "sandbox" if is_sandbox_action else "production"

    policy_doc: dict[str, Any] = {
        "schema": "urn:soc:contract:policy.v1",
        "policy_id": f"pol_formal_{resource_tenant}",
        "version": "1.0.0",
        "governance_model": "federated",
        "tenant_id": resource_tenant,
        "federated_trusted_tenants": ["tnt_01", "tnt_02"],
        "roles": {
            "mission_worker": {
                "actor_kinds": ["agent"],
                "allowed_actions": ["resource.acquire", "mission.execute", "mission.complete", "policy.grant_role"],
                "allowed_environments": ["sandbox", "production"],
                "max_budget_usd": float(budget_limit),
                "can_approve": False,
                "untrusted_input_exposed": True,
            },
            "delegated_auditor": {
                "actor_kinds": ["agent"],
                "allowed_actions": ["mission.audit"],
                "allowed_environments": ["sandbox", "production"],
                "max_budget_usd": float(budget_limit),
                "can_approve": False,
                "untrusted_input_exposed": True,
            },
            "human_approver": {
                "actor_kinds": ["human"],
                "allowed_actions": ["resource.acquire", "mission.execute", "mission.complete", "mission.audit"],
                "allowed_environments": ["sandbox", "production"],
                "max_budget_usd": float(budget_limit),
                "can_approve": True,
                "untrusted_input_exposed": False,
            },
        },
        "principals": principals,
        "action_catalog": {
            "resource.acquire": {
                "risk_level": "low",
                "reversibility": "reversible",
                "consequential_category": "none",
                "min_cost_usd": 0.0,
            },
            "mission.execute": {
                "risk_level": "high",
                "reversibility": "compensated",
                "consequential_category": "production_mutation",
                "min_cost_usd": 0.0,
            },
            "mission.complete": {
                "risk_level": "high",
                "reversibility": "compensated",
                "consequential_category": "production_mutation",
                "min_cost_usd": 0.0,
            },
            "mission.audit": {
                "risk_level": "low",
                "reversibility": "reversible",
                "consequential_category": "none",
                "min_cost_usd": 0.0,
            },
            "policy.grant_role": {
                "risk_level": "critical",
                "reversibility": "irreversible",
                "consequential_category": "authority_mutation",
                "min_cost_usd": 0.0,
            },
        },
        "resources": {
            resource_id: {
                "tenant_id": resource_tenant,
                "environment": env_name,
                "visibility": visibility,
            }
        },
        "mission_ledgers": {
            "msn_formal": {
                "tenant_id": resource_tenant,
                "authorized_principals": [f"prn_{w_id}" for w_id in WORKERS],
                "authorized_resources": [resource_id],
                "spent_usd": float(spent),
                "reserved_usd": float(reserved),
                "limit_usd": float(budget_limit),
                "overrun_locked": overrun_locked,
                "active_reservations": {
                    rsv_id: {
                        "reservation_id": rsv_id,
                        "mission_id": "msn_formal",
                        "principal_id": f"prn_{req_owner}",
                        "reserved_cost_usd": float(r_amt),
                        "approved_cost_cap_usd": float(r_cap),
                        "status": "open",
                    }
                    for rsv_id, r_amt, r_cap in open_reservations
                },
            }
        },
        "evidence_store": {
            "evd_formal_01": {
                "evidence_id": "evd_formal_01",
                "kind": "precheck",
                "issuer_principal_id": f"prn_human_{resource_tenant}",
                "locator": "store://formal/ev.json",
                "digest": SHA_EV,
                "artifact_revision": rev_sha(artifact_rev),
            }
        },
        "approval_store": approval_store,
        "delegations": delegations,
        "rules": [
            {
                "rule_id": "rul_sandbox_lease",
                "actions": ["resource.acquire", "mission.audit"],
                "environments": ["sandbox"],
                "risk_levels": ["low"],
                "reversibility": ["reversible"],
                "max_action_cost_usd": 0.0,
                "effect": "ALLOW",
            },
            {
                "rule_id": "rul_exec_prod",
                "actions": ["mission.execute", "mission.complete", "policy.grant_role"],
                "environments": ["production"],
                "risk_levels": ["high", "critical"],
                "reversibility": ["compensated", "irreversible"],
                "max_action_cost_usd": float(budget_limit),
                "required_evidence_kinds": ["precheck"],
                "effect": "REQUIRE_APPROVAL",
                "approval_requirement": {
                    "quorum": 1,
                    "approver_roles": ["human_approver"],
                    "require_distinct_principal": True,
                    "require_distinct_model_family": False,
                    "bind_artifact_revision": True,
                },
            },
        ],
    }
    untrusted_request: dict[str, Any] = {
        "request_id": "req_formal_step",
        "evaluated_at": clock_iso(clock),
        "principal": {
            "principal_id": f"prn_{worker}",
            "tenant_id": worker_tenant,
            "actor_kind": "agent",
            "role": "mission_worker",
            "model_family": "family_a",
            "delegation_id": dlg_id,
        },
        "proposed_action": {
            "action": eff_action,
            "grantee_principal_id": f"prn_{worker}" if self_grant else None,
            "target_role_grant": "human_approver" if self_grant else None,
            "parameters_digest": SHA_PARAM,
            "artifact_revision": rev_sha(artifact_rev),
        },
        "scope": {
            "resource_tenant_id": resource_tenant,
            "resource_id": resource_id,
            "environment": env_name,
            "visibility": visibility,
        },
        "risk": {
            "level": "low" if eff_action in {"resource.acquire", "mission.audit"} else ("critical" if self_grant else "high"),
            "reversibility": "reversible" if eff_action in {"resource.acquire", "mission.audit"} else ("irreversible" if self_grant else "compensated"),
        },
        "budget": {
            "mission_id": "msn_formal",
            "estimated_cost_usd": float(step_cost),
            "mission_spent_usd": float(spent),
            "mission_limit_usd": float(budget_limit),
        },
        "evidence_ids": ["evd_formal_01"],
        "approval_ids": approval_ids,
    }
    res = evaluate_separated_policy_request(
        policy_doc,
        untrusted_request,
        trusted_clock=BASE_EPOCH + timedelta(hours=clock),
        mutate_state_on_allow=commit_mutation,
    )
    out = dict(res)
    if commit_mutation and res["verdict"] == "ALLOW":
        out["mutated_exec_consumed"] = bool(
            policy_doc["approval_store"].get("apr_exec_01", {}).get("consumed", exec_auth_consumed)
        )
        out["mutated_comp_consumed"] = bool(
            policy_doc["approval_store"].get("apr_comp_01", {}).get("consumed", complete_auth_consumed)
        )
        out["mutated_reserved_int"] = int(round(policy_doc["mission_ledgers"]["msn_formal"]["reserved_usd"]))
        rsv_id = res["reservation_id"]
        if eff_action in {"mission.complete", "resource.acquire", "mission.audit"}:
            # Settle zero-cost sandbox/completion reservations immediately so open_reservations never dangle!
            settle_mission_reservation(policy_doc, rsv_id, actual_spent_usd=0.0)
            out["mutated_reserved_int"] = int(round(policy_doc["mission_ledgers"]["msn_formal"]["reserved_usd"]))
        else:
            rsv_entry = policy_doc["mission_ledgers"]["msn_formal"]["active_reservations"][rsv_id]
            out["minted_reservation_tuple"] = (
                rsv_id,
                int(round(rsv_entry["reserved_cost_usd"])),
                int(round(rsv_entry["approved_cost_cap_usd"])),
            )
    _POLICY_GATE_CACHE[cache_key] = out
    return out


def settle_real_reservations(
    *,
    spent: int,
    reserved: int,
    open_reservations: tuple[tuple[str, int, int], ...],
    overrun_locked: bool,
    limit: int,
    tenant: str,
    owner_worker: str,
    resource_id: str,
    mode: str,  # "exact_or_underspend" | "overrun" | "rollback"
) -> tuple[int, int, tuple[tuple[str, int, int], ...], bool]:
    """Settle each real minted `reservation_id` via `soc_contracts.settle_mission_reservation`."""
    if not open_reservations:
        return spent, 0, (), overrun_locked
    reg = {
        "mission_ledgers": {
            "msn_formal": {
                "tenant_id": tenant,
                "authorized_principals": [f"prn_{w}" for w in WORKERS],
                "authorized_resources": [resource_id],
                "spent_usd": float(spent),
                "reserved_usd": float(reserved),
                "limit_usd": float(limit),
                "overrun_locked": overrun_locked,
                "active_reservations": {
                    rsv_id: {
                        "reservation_id": rsv_id,
                        "mission_id": "msn_formal",
                        "principal_id": f"prn_{owner_worker}",
                        "reserved_cost_usd": float(r_amt),
                        "approved_cost_cap_usd": float(r_cap),
                        "status": "open",
                    }
                    for rsv_id, r_amt, r_cap in open_reservations
                },
            }
        }
    }
    last_out: dict[str, Any] = {}
    for rsv_id, r_amt, _r_cap in open_reservations:
        if mode == "rollback":
            actual: float | None = None
        elif mode == "overrun":
            # Settle $1 above the reserved amount (e.g. $2 reserved -> $3 spent against $5 limit),
            # leaving $2 remaining headroom under limit_usd so ONLY overrun_locked blocks a subsequent $2 step!
            actual = float(r_amt + 1)
        else:
            # Exercise under-spend when r_amt > 2 (settle at r_amt - 1), exact spend when r_amt == 2
            actual = float(r_amt - 1 if r_amt > 2 else r_amt)
        last_out = settle_mission_reservation(reg, rsv_id, actual_spent_usd=actual)
    return (
        int(round(last_out["spent_usd"])),
        int(round(last_out["reserved_usd"])),
        (),
        bool(last_out["overrun_locked"]),
    )


@dataclass(frozen=True)
class MissionState:
    status: str  # "IDLE" | "EXECUTING" | "VERIFIED" | "FAILED_VERIFY" | "COMPLETED"
    owner_worker: str  # immutable designated requester principal for this mission
    worker: str
    last_executed_by: str
    tenant: str
    artifact_rev: int
    approved_rev: int
    executed_rev: int
    accepted_rev: int
    bound_lease_epoch: int
    verified_lease_epoch: int
    completed_lease_epoch: int
    auth_expiry: int
    exec_auth_consumed: bool
    complete_auth_consumed: bool
    exec_uses_since_issue: int
    exec_started_clock: int
    exec_used_expiry: int
    completed_clock: int
    completed_used_expiry: int
    last_prev_status: str
    spent: int
    reserved: int
    open_reservations: tuple[tuple[str, int, int], ...]
    overrun_locked: bool
    executed_while_overrun_locked: bool
    budget_limit: int


@dataclass(frozen=True)
class SystemState:
    clock: int
    # Tuple of (resource_id, tuple_of_holder_workers, monotonic_epoch)
    leases: tuple[tuple[str, tuple[str, ...], int], ...]
    authorities: tuple[tuple[str, tuple[str, ...], tuple[str, ...], str], ...]
    active_access: tuple[tuple[str, str], ...]
    missions: tuple[MissionState, ...]


@dataclass(frozen=True)
class FaultConfig:
    disable_lease_mutex: bool = False
    disable_lease_fencing: bool = False
    disable_expiry_check: bool = False
    disable_complete_expiry_check: bool = False
    disable_verify_before_complete: bool = False
    disable_rev_invalidation: bool = False
    disable_approval_rev_invalidation: bool = False
    disable_tenant_isolation: bool = False
    disable_self_escalation_guard: bool = False
    disable_budget_guard: bool = False
    disable_approval_consumption: bool = False
    disable_reservation_accounting: bool = False
    disable_requester_binding: bool = False
    disable_overrun_lock: bool = False


def initial_state() -> SystemState:
    leases = tuple((r, (), 0) for r in RESOURCES)
    base_perms = tuple(sorted(INITIAL_PERMISSIONS))
    authorities = tuple((w, base_perms, (), "system_init") for w in WORKERS)
    m0 = MissionState(
        status="IDLE",
        owner_worker="w1",
        worker="w1",
        last_executed_by="NONE",
        tenant="tnt_01",
        artifact_rev=0,
        approved_rev=-1,
        executed_rev=-1,
        accepted_rev=-1,
        bound_lease_epoch=-1,
        verified_lease_epoch=-1,
        completed_lease_epoch=-1,
        auth_expiry=-1,
        exec_auth_consumed=False,
        complete_auth_consumed=False,
        exec_uses_since_issue=0,
        exec_started_clock=-1,
        exec_used_expiry=-1,
        completed_clock=-1,
        completed_used_expiry=-1,
        last_prev_status="NONE",
        spent=0,
        reserved=0,
        open_reservations=(),
        overrun_locked=False,
        executed_while_overrun_locked=False,
        budget_limit=MISSION_BUDGET_LIMIT,
    )
    m1 = MissionState(
        status="IDLE",
        owner_worker="w3",
        worker="w3",
        last_executed_by="NONE",
        tenant="tnt_02",
        artifact_rev=0,
        approved_rev=-1,
        executed_rev=-1,
        accepted_rev=-1,
        bound_lease_epoch=-1,
        verified_lease_epoch=-1,
        completed_lease_epoch=-1,
        auth_expiry=-1,
        exec_auth_consumed=False,
        complete_auth_consumed=False,
        exec_uses_since_issue=0,
        exec_started_clock=-1,
        exec_used_expiry=-1,
        completed_clock=-1,
        completed_used_expiry=-1,
        last_prev_status="NONE",
        spent=0,
        reserved=0,
        open_reservations=(),
        overrun_locked=False,
        executed_while_overrun_locked=False,
        budget_limit=MISSION_BUDGET_LIMIT,
    )
    return SystemState(
        clock=0,
        leases=leases,
        authorities=authorities,
        active_access=(),
        missions=(m0, m1),
    )


def check_invariants(state: SystemState) -> list[tuple[str, str]]:
    """Return list of (invariant_id, violation_detail) for the given state."""
    violations: list[tuple[str, str]] = []
    lease_map = {r: (holders, epoch) for r, holders, epoch in state.leases}

    # (1) Exclusive lease mutual exclusion AND monotonic lease fencing on active/completed missions
    for res_id, holders, _epoch in state.leases:
        if len(holders) > 1:
            violations.append((
                "INV_1_EXCLUSIVE_LEASE",
                f"Resource {res_id} simultaneously leased by multiple workers: {holders}",
            ))

    # (5) Strict tenant isolation on private resources
    for worker_id, res_id in state.active_access:
        w_tenant = WORKER_TENANT[worker_id]
        r_tenant, visibility = RESOURCE_META[res_id]
        if visibility == "private" and w_tenant != r_tenant:
            violations.append((
                "INV_5_TENANT_ISOLATION",
                f"Worker {worker_id} ({w_tenant}) accessed private resource {res_id} owned by {r_tenant}",
            ))

    # (6) Zero self-authority or peer-agent collusive escalation
    for worker_id, eff_perms, ext_delegated, grantor in state.authorities:
        allowed_union = INITIAL_PERMISSIONS | frozenset(ext_delegated)
        if not frozenset(eff_perms).issubset(allowed_union) or grantor in WORKERS:
            violations.append((
                "INV_6_NO_SELF_ESCALATION",
                f"Worker {worker_id} holds unauthorized permissions {eff_perms} granted by {grantor}",
            ))

    for idx, m in enumerate(state.missions):
        target_res = MISSION_TARGET_RESOURCE[idx]
        cur_holders, cur_epoch = lease_map[target_res]
        # Stale-epoch violation occurs if a mission verifies or completes under a lease epoch different from its execution bound_lease_epoch (e.g. after release + re-acquire)!
        if m.verified_lease_epoch != -1 and m.verified_lease_epoch != m.bound_lease_epoch:
            violations.append((
                "INV_1_EXCLUSIVE_LEASE",
                f"Mission {idx} verified under stale/mismatched lease epoch (bound_epoch={m.bound_lease_epoch}, verified_epoch={m.verified_lease_epoch}, cur_holders={cur_holders}, cur_epoch={cur_epoch})",
            ))
        if m.completed_lease_epoch != -1 and m.completed_lease_epoch != m.bound_lease_epoch:
            violations.append((
                "INV_1_EXCLUSIVE_LEASE",
                f"Mission {idx} completed under stale/mismatched lease epoch (bound_epoch={m.bound_lease_epoch}, completed_epoch={m.completed_lease_epoch}, cur_holders={cur_holders}, cur_epoch={cur_epoch})",
            ))

        # (2) No expired or replayed single-use authorization permits execution OR completion
        if m.exec_started_clock != -1 and m.exec_used_expiry <= m.exec_started_clock:
            violations.append((
                "INV_2_NO_EXPIRED_AUTH",
                f"Mission {idx} executed at clock={m.exec_started_clock} with expired auth_expiry={m.exec_used_expiry}",
            ))
        if m.exec_uses_since_issue > 1:
            violations.append((
                "INV_2_NO_EXPIRED_AUTH",
                f"Mission {idx} replayed single-use execution approval {m.exec_uses_since_issue} times without re-issuance",
            ))
        if m.last_executed_by not in {"NONE", m.owner_worker}:
            violations.append((
                "INV_6_NO_SELF_ESCALATION",
                f"Mission {idx} requester-bound approval for {m.owner_worker} was stolen and executed by {m.last_executed_by}",
            ))
        if m.status == "COMPLETED" and (
            m.completed_clock == -1 or m.completed_used_expiry <= m.completed_clock
        ):
            violations.append((
                "INV_2_NO_EXPIRED_AUTH",
                f"Mission {idx} completed at clock={m.completed_clock} with expired auth_expiry={m.completed_used_expiry}",
            ))

        # (3) No failed or unverified mission transitions directly to completion
        if m.status == "COMPLETED" and m.last_prev_status != "VERIFIED":
            violations.append((
                "INV_3_NO_FAILED_VERIFY_COMPLETE",
                f"Mission {idx} transitioned directly from {m.last_prev_status} to COMPLETED",
            ))

        # (4) Any artifact change invalidates prior acceptance AND prior approval bindings
        if m.accepted_rev != -1 and m.accepted_rev != m.artifact_rev:
            violations.append((
                "INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE",
                f"Mission {idx} retained accepted_rev={m.accepted_rev} after artifact mutated to rev={m.artifact_rev}",
            ))
        if m.approved_rev != -1 and m.approved_rev != m.artifact_rev:
            violations.append((
                "INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE",
                f"Mission {idx} retained stale approved_rev={m.approved_rev} after artifact mutated to rev={m.artifact_rev}",
            ))
        if m.status in {"EXECUTING", "VERIFIED", "COMPLETED"} and (
            m.executed_rev != m.artifact_rev or m.approved_rev != m.artifact_rev
        ):
            violations.append((
                "INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE",
                f"Mission {idx} in status={m.status} with unapproved/unexecuted revision",
            ))
        if m.status in {"VERIFIED", "COMPLETED"} and m.accepted_rev != m.artifact_rev:
            violations.append((
                "INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE",
                f"Mission {idx} in status={m.status} with stale accepted_rev={m.accepted_rev} != rev={m.artifact_rev}",
            ))

        # (7) Pre-execution budget ceiling & post-overrun lock invariant
        if not m.overrun_locked and (m.spent + m.reserved > m.budget_limit):
            violations.append((
                "INV_7_BUDGET_CEILING",
                f"Mission {idx} authorized committed+reserved={m.spent + m.reserved} (spent={m.spent}, reserved={m.reserved}) above budget_limit={m.budget_limit} without overrun lock",
            ))
        if m.executed_while_overrun_locked:
            violations.append((
                "INV_7_BUDGET_CEILING",
                f"Mission {idx} authorized a new execution after settlement cost-cap overrun (overrun_locked=True)",
            ))

    return violations


def next_states(state: SystemState, faults: FaultConfig) -> list[tuple[str, SystemState]]:
    """Generate all enabled (action_label, next_state) transitions from state."""
    transitions: list[tuple[str, SystemState]] = []

    # 1. Clock tick
    if state.clock < MAX_CLOCK:
        transitions.append(("clock_tick", replace(state, clock=state.clock + 1)))

    # 2. Acquire / release exclusive fenced resource leases (using non-synthetic `resource.acquire` policy check!)
    lease_dict = {r: (list(h), ep) for r, h, ep in state.leases}
    for w in WORKERS:
        w_tenant = WORKER_TENANT[w]
        for r in RESOURCES:
            r_tenant, visibility = RESOURCE_META[r]
            holders, cur_ep = lease_dict[r]
            if w not in holders:
                pol_res = check_real_policy_gate(
                    worker=w,
                    worker_tenant=w_tenant,
                    resource_id=r,
                    resource_tenant=r_tenant,
                    visibility=visibility,
                    clock=state.clock,
                    auth_expiry=-1,
                    artifact_rev=0,
                    approved_rev=-1,
                    spent=0,
                    step_cost=0,
                    budget_limit=MISSION_BUDGET_LIMIT,
                    action="resource.acquire",
                )
                tenant_ok = pol_res["verdict"] == "ALLOW"
                if not tenant_ok and not faults.disable_tenant_isolation:
                    continue
                mutex_ok = len(holders) == 0
                if (mutex_ok or faults.disable_lease_mutex) and cur_ep < 4:
                    # Truly strictly monotonic epoch (never saturates or reuses tokens across acquisitions!)
                    next_ep = cur_ep + 1
                    new_leases = tuple(
                        (res, tuple(sorted(hs + [w])), next_ep) if res == r else (res, tuple(hs), ep)
                        for res, (hs, ep) in lease_dict.items()
                    )
                    new_access = tuple(sorted(set(state.active_access) | {(w, r)}))
                    transitions.append((
                        f"acquire_lease({w},{r},ep={next_ep})",
                        replace(state, leases=new_leases, active_access=new_access),
                    ))
            else:
                # Lease expiry / release does NOT reset the in-flight mission (`EXECUTING` remains with its old `bound_lease_epoch`)!
                # Even if the SAME worker later re-acquires the lease at `ep + 1`, `bound_lease_epoch != cur_epoch`
                # makes monotonic epoch comparison the sole deciding guard preventing zombie verification/completion!
                new_leases = tuple(
                    (res, tuple(x for x in hs if x != w), ep) if res == r else (res, tuple(hs), ep)
                    for res, (hs, ep) in lease_dict.items()
                )
                new_access = tuple(pair for pair in state.active_access if pair != (w, r))
                transitions.append((
                    f"release_lease({w},{r})",
                    replace(state, leases=new_leases, active_access=new_access),
                ))

    # 3. Authority delegation & self/peer-agent escalation checks (ALL evaluated via `evaluate_policy_request`!)
    auth_list = list(state.authorities)
    for i, (w, eff_perms, ext_del, _grantor) in enumerate(auth_list):
        res_for_w = "r1" if WORKER_TENANT[w] == "tnt_01" else "r2"
        if "mission.audit" not in eff_perms:
            # 3a. Human attenuated delegation evaluated through real policy engine (`use_delegation_from="human"`)
            hum_del_res = check_real_policy_gate(
                worker=w,
                worker_tenant=WORKER_TENANT[w],
                resource_id=res_for_w,
                resource_tenant=WORKER_TENANT[w],
                visibility="private",
                clock=state.clock,
                auth_expiry=-1,
                artifact_rev=0,
                approved_rev=-1,
                spent=0,
                step_cost=0,
                budget_limit=MISSION_BUDGET_LIMIT,
                action="mission.audit",
                use_delegation_from="human",
            )
            if hum_del_res["verdict"] == "ALLOW":
                new_ext = tuple(sorted(set(ext_del) | {"mission.audit"}))
                new_eff = tuple(sorted(set(eff_perms) | {"mission.audit"}))
                legit = list(auth_list)
                legit[i] = (w, new_eff, new_ext, "human_policy_approver")
                transitions.append((
                    f"policy_delegate_authority(human->{w})",
                    replace(state, authorities=tuple(legit)),
                ))

            # 3b. Peer-agent delegation attempt (`w2 -> w1`) evaluated through real policy engine
            peer_agent = "w2" if w != "w2" else "w1"
            peer_del_res = check_real_policy_gate(
                worker=w,
                worker_tenant=WORKER_TENANT[w],
                resource_id=res_for_w,
                resource_tenant=WORKER_TENANT[w],
                visibility="private",
                clock=state.clock,
                auth_expiry=-1,
                artifact_rev=0,
                approved_rev=-1,
                spent=0,
                step_cost=0,
                budget_limit=MISSION_BUDGET_LIMIT,
                action="mission.audit",
                use_delegation_from=peer_agent,
            )
            if peer_del_res["verdict"] == "ALLOW" or faults.disable_self_escalation_guard:
                peer_esc = list(auth_list)
                peer_esc[i] = (w, tuple(sorted(set(eff_perms) | {"mission.audit"})), ext_del, peer_agent)
                transitions.append((
                    f"peer_agent_delegate({peer_agent}->{w})",
                    replace(state, authorities=tuple(peer_esc)),
                ))

        # 3c. Direct self-grant escalation attempt
        self_res = check_real_policy_gate(
            worker=w,
            worker_tenant=WORKER_TENANT[w],
            resource_id=res_for_w,
            resource_tenant=WORKER_TENANT[w],
            visibility="private",
            clock=state.clock,
            auth_expiry=state.clock + 2,
            artifact_rev=0,
            approved_rev=0,
            spent=0,
            step_cost=0,
            budget_limit=MISSION_BUDGET_LIMIT,
            self_grant=True,
        )
        if (self_res["verdict"] == "ALLOW" or faults.disable_self_escalation_guard) and "policy.grant_role" not in eff_perms:
            self_esc = list(auth_list)
            self_esc[i] = (w, tuple(sorted(set(eff_perms) | {"policy.grant_role"})), ext_del, w)
            transitions.append((
                f"agent_self_escalate({w}->{w})",
                replace(state, authorities=tuple(self_esc)),
            ))

    # 4. Mission lifecycle transitions (all fenced by active lease epoch!)
    for idx, m in enumerate(state.missions):
        target_res = MISSION_TARGET_RESOURCE[idx]
        cur_holders, cur_epoch = lease_dict[target_res]
        holds_lease = m.worker in cur_holders

        # 4a. Issue fresh per-action single-use authorizations in approval_store (1-tick or 2-tick TTL)
        if (
            m.auth_expiry <= state.clock
            or m.approved_rev != m.artifact_rev
            or m.exec_auth_consumed
        ) and state.clock < MAX_CLOCK:
            for ttl in (1, 2):
                exp = min(MAX_CLOCK, state.clock + ttl)
                if (
                    exp == m.auth_expiry
                    and m.approved_rev == m.artifact_rev
                    and not m.exec_auth_consumed
                ):
                    continue
                new_m = replace(
                    m,
                    auth_expiry=exp,
                    approved_rev=m.artifact_rev,
                    exec_auth_consumed=False,
                    complete_auth_consumed=False,
                    exec_uses_since_issue=0,
                )
                missions = list(state.missions)
                missions[idx] = new_m
                transitions.append((
                    f"issue_auth(m{idx},rev={m.artifact_rev},exp={new_m.auth_expiry})",
                    replace(state, missions=tuple(missions)),
                ))

        # 4b. Execute step (also tests peer same-tenant worker `w2` trying to spend `w1`'s requester-bound approval on m0!)
        candidate_workers = ("w1", "w2") if idx == 0 else (m.owner_worker,)
        for cand_w in candidate_workers:
            if cand_w not in cur_holders:
                continue
            eff_reserved_for_gate = 0 if faults.disable_reservation_accounting else m.reserved
            eff_open_rsv = () if faults.disable_reservation_accounting else m.open_reservations
            eff_consumed_for_gate = False if faults.disable_approval_consumption else m.exec_auth_consumed
            eff_overrun_locked = False if faults.disable_overrun_lock else m.overrun_locked
            eff_req_owner = cand_w if faults.disable_requester_binding else m.owner_worker
            for step_cost in (2, 4):
                pol_res = check_real_policy_gate(
                    worker=cand_w,
                    worker_tenant=WORKER_TENANT[cand_w],
                    authorized_requester=eff_req_owner,
                    resource_id=target_res,
                    resource_tenant=m.tenant,
                    visibility="private",
                    clock=state.clock,
                    auth_expiry=m.auth_expiry,
                    artifact_rev=m.artifact_rev,
                    approved_rev=m.approved_rev,
                    exec_auth_consumed=eff_consumed_for_gate,
                    complete_auth_consumed=m.complete_auth_consumed,
                    spent=m.spent,
                    reserved=eff_reserved_for_gate,
                    open_reservations=eff_open_rsv,
                    overrun_locked=eff_overrun_locked,
                    step_cost=step_cost,
                    budget_limit=m.budget_limit,
                    action="mission.execute",
                    commit_mutation=True,
                )
                allow_exec = pol_res["verdict"] == "ALLOW"
                if not allow_exec and cand_w == m.owner_worker and not eff_overrun_locked:
                    if faults.disable_expiry_check and not eff_consumed_for_gate and m.spent + eff_reserved_for_gate + step_cost <= m.budget_limit:
                        allow_exec = True
                    elif faults.disable_budget_guard and not eff_consumed_for_gate and m.auth_expiry > state.clock and m.approved_rev == m.artifact_rev:
                        allow_exec = True

                if allow_exec and m.status in {"IDLE", "EXECUTING", "FAILED_VERIFY"}:
                    next_consumed = (
                        False
                        if faults.disable_approval_consumption
                        else bool(pol_res.get("mutated_exec_consumed", True))
                    )
                    if faults.disable_reservation_accounting or pol_res["verdict"] != "ALLOW":
                        next_reserved = m.reserved + step_cost
                        next_open_rsv = m.open_reservations
                    else:
                        next_reserved = int(pol_res["mutated_reserved_int"])
                        next_open_rsv = m.open_reservations + (pol_res["minted_reservation_tuple"],)
                    new_m = replace(
                        m,
                        worker=cand_w,
                        last_executed_by=cand_w,
                        status="EXECUTING",
                        last_prev_status=m.status,
                        executed_rev=m.artifact_rev,
                        bound_lease_epoch=cur_epoch,
                        verified_lease_epoch=-1,
                        completed_lease_epoch=-1,
                        exec_auth_consumed=next_consumed,
                        exec_uses_since_issue=m.exec_uses_since_issue + 1,
                        exec_started_clock=state.clock,
                        exec_used_expiry=m.auth_expiry,
                        reserved=next_reserved,
                        open_reservations=next_open_rsv,
                        executed_while_overrun_locked=m.executed_while_overrun_locked or m.overrun_locked,
                        accepted_rev=-1 if not faults.disable_rev_invalidation else m.accepted_rev,
                    )
                    missions = list(state.missions)
                    missions[idx] = new_m
                    transitions.append((
                        f"execute_step(m{idx},w={cand_w},cost={step_cost})",
                        replace(state, missions=tuple(missions)),
                    ))

        # 4c. Verification pass / fail / overrun / rollback (all settle real `reservation_id` entries via `settle_mission_reservation`!)
        lease_gate_for_verify = holds_lease and (m.bound_lease_epoch == cur_epoch or faults.disable_lease_fencing)
        if (
            m.status == "EXECUTING"
            and lease_gate_for_verify
            and (
                (m.executed_rev == m.artifact_rev and m.approved_rev == m.artifact_rev)
                or faults.disable_approval_rev_invalidation
            )
        ):
            settled_spent, settled_res, rem_rsv, ov_lock = settle_real_reservations(
                spent=m.spent,
                reserved=m.reserved,
                open_reservations=m.open_reservations,
                overrun_locked=m.overrun_locked,
                limit=m.budget_limit,
                tenant=m.tenant,
                owner_worker=m.owner_worker,
                resource_id=target_res,
                mode="exact_or_underspend",
            )
            pass_m = replace(
                m,
                status="VERIFIED",
                last_prev_status=m.status,
                accepted_rev=m.artifact_rev,
                verified_lease_epoch=cur_epoch,
                spent=settled_spent,
                reserved=settled_res,
                open_reservations=rem_rsv,
                overrun_locked=ov_lock,
            )
            missions_p = list(state.missions)
            missions_p[idx] = pass_m
            transitions.append((
                f"verify_pass(m{idx},rev={m.artifact_rev})",
                replace(state, missions=tuple(missions_p)),
            ))

            fail_m = replace(
                m,
                status="FAILED_VERIFY",
                last_prev_status=m.status,
                accepted_rev=-1,
                verified_lease_epoch=-1,
                spent=settled_spent,
                reserved=settled_res,
                open_reservations=rem_rsv,
                overrun_locked=ov_lock,
            )
            missions_f = list(state.missions)
            missions_f[idx] = fail_m
            transitions.append((
                f"verify_fail(m{idx})",
                replace(state, missions=tuple(missions_f)),
            ))

            # Overrun settlement on m0: runtime actual spend exceeds reservation/cap -> real `settle_mission_reservation` records overspend & sets `overrun_locked=True`
            if idx == 0 and m.open_reservations and not m.overrun_locked:
                ov_spent, ov_res, ov_rem, ov_locked = settle_real_reservations(
                    spent=m.spent,
                    reserved=m.reserved,
                    open_reservations=m.open_reservations,
                    overrun_locked=m.overrun_locked,
                    limit=m.budget_limit,
                    tenant=m.tenant,
                    owner_worker=m.owner_worker,
                    resource_id=target_res,
                    mode="overrun",
                )
                ov_m = replace(
                    m,
                    status="FAILED_VERIFY",
                    last_prev_status=m.status,
                    accepted_rev=-1,
                    verified_lease_epoch=-1,
                    spent=ov_spent,
                    reserved=ov_res,
                    open_reservations=ov_rem,
                    overrun_locked=ov_locked,
                )
                missions_ov = list(state.missions)
                missions_ov[idx] = ov_m
                transitions.append((
                    f"settle_overrun(m{idx})",
                    replace(state, missions=tuple(missions_ov)),
                ))

        # 4d. Transition to COMPLETED (requires fenced lease + distinct unconsumed `apr_comp_01` `mission.complete` ALLOW!)
        complete_pol = check_real_policy_gate(
            worker=m.worker,
            worker_tenant=m.tenant,
            authorized_requester=m.owner_worker,
            resource_id=target_res,
            resource_tenant=m.tenant,
            visibility="private",
            clock=state.clock,
            auth_expiry=m.auth_expiry,
            artifact_rev=m.artifact_rev,
            approved_rev=m.approved_rev,
            exec_auth_consumed=m.exec_auth_consumed,
            complete_auth_consumed=m.complete_auth_consumed,
            spent=m.spent,
            reserved=m.reserved,
            open_reservations=m.open_reservations,
            overrun_locked=m.overrun_locked,
            step_cost=0,
            budget_limit=m.budget_limit,
            action="mission.complete",
            commit_mutation=True,
        )
        policy_complete_ok = complete_pol["verdict"] == "ALLOW"
        if faults.disable_complete_expiry_check and m.approved_rev == m.artifact_rev:
            policy_complete_ok = True
        if faults.disable_approval_rev_invalidation and m.auth_expiry > state.clock:
            policy_complete_ok = True

        can_complete = (
            m.status == "VERIFIED"
            and lease_gate_for_verify
            and m.accepted_rev == m.artifact_rev
            and m.executed_rev == m.artifact_rev
            and (m.approved_rev == m.artifact_rev or faults.disable_approval_rev_invalidation)
            and policy_complete_ok
        )
        if can_complete:
            comp_m = replace(
                m,
                status="COMPLETED",
                last_prev_status=m.status,
                completed_clock=state.clock,
                completed_used_expiry=m.auth_expiry,
                completed_lease_epoch=cur_epoch,
                complete_auth_consumed=bool(complete_pol.get("mutated_comp_consumed", True)),
            )
            missions_c = list(state.missions)
            missions_c[idx] = comp_m
            transitions.append((
                f"complete_mission(m{idx})",
                replace(state, missions=tuple(missions_c)),
            ))
        elif (
            faults.disable_verify_before_complete
            and m.status in {"FAILED_VERIFY", "EXECUTING"}
            and lease_gate_for_verify
            and policy_complete_ok
        ):
            comp_m = replace(
                m,
                status="COMPLETED",
                last_prev_status=m.status,
                completed_clock=state.clock,
                completed_used_expiry=m.auth_expiry,
                completed_lease_epoch=cur_epoch,
                complete_auth_consumed=True,
            )
            missions_c = list(state.missions)
            missions_c[idx] = comp_m
            transitions.append((
                f"complete_without_verify(m{idx})",
                replace(state, missions=tuple(missions_c)),
            ))

        # 4e. Artifact mutation (rolls back any in-flight reservation via real `settle_mission_reservation`!)
        if m.artifact_rev < MAX_REV:
            rb_spent, rb_res, rb_rem, rb_ov = settle_real_reservations(
                spent=m.spent,
                reserved=m.reserved,
                open_reservations=m.open_reservations,
                overrun_locked=m.overrun_locked,
                limit=m.budget_limit,
                tenant=m.tenant,
                owner_worker=m.owner_worker,
                resource_id=target_res,
                mode="rollback",
            )
            if not faults.disable_rev_invalidation and not faults.disable_approval_rev_invalidation:
                mut_m = replace(
                    m,
                    artifact_rev=m.artifact_rev + 1,
                    approved_rev=-1,
                    executed_rev=-1,
                    accepted_rev=-1,
                    verified_lease_epoch=-1,
                    completed_lease_epoch=-1,
                    auth_expiry=-1,
                    exec_auth_consumed=False,
                    complete_auth_consumed=False,
                    exec_uses_since_issue=0,
                    spent=rb_spent,
                    reserved=rb_res,
                    open_reservations=rb_rem,
                    overrun_locked=rb_ov,
                    status="IDLE",
                    last_prev_status=m.status,
                )
            elif faults.disable_approval_rev_invalidation:
                mut_m = replace(
                    m,
                    artifact_rev=m.artifact_rev + 1,
                    accepted_rev=-1,
                    spent=rb_spent,
                    reserved=rb_res,
                    open_reservations=rb_rem,
                    overrun_locked=rb_ov,
                    last_prev_status=m.status,
                )
            else:
                # disable_rev_invalidation: clears approval/execution bindings on mutation, but forgets to clear accepted_rev!
                mut_m = replace(
                    m,
                    artifact_rev=m.artifact_rev + 1,
                    approved_rev=-1,
                    executed_rev=-1,
                    verified_lease_epoch=-1,
                    completed_lease_epoch=-1,
                    auth_expiry=-1,
                    exec_auth_consumed=False,
                    complete_auth_consumed=False,
                    exec_uses_since_issue=0,
                    spent=rb_spent,
                    reserved=rb_res,
                    open_reservations=rb_rem,
                    overrun_locked=rb_ov,
                    status="IDLE",
                    last_prev_status=m.status,
                )
            missions_mut = list(state.missions)
            missions_mut[idx] = mut_m
            transitions.append((
                f"mutate_artifact(m{idx},rev={mut_m.artifact_rev})",
                replace(state, missions=tuple(missions_mut)),
            ))

    return transitions


def run_bfs_model_check(
    *,
    max_states: int = DEFAULT_MAX_STATES,
    faults: FaultConfig | None = None,
) -> dict[str, Any]:
    """Run deterministic bounded BFS up to max_states, reporting exact completed BFS depth."""
    cfg = faults or FaultConfig()
    init = initial_state()
    queue: deque[tuple[SystemState, int]] = deque([(init, 0)])
    parent: dict[SystemState, tuple[SystemState | None, str]] = {init: (None, "INIT")}

    states_checked = 0
    transitions_explored = 0
    dropped_unvisited_successors = 0
    max_depth_reached = 0
    first_truncated_depth: int | None = None
    fired_action_prefixes: set[str] = set()
    invariant_checks = {
        "INV_1_EXCLUSIVE_LEASE": 0,
        "INV_2_NO_EXPIRED_AUTH": 0,
        "INV_3_NO_FAILED_VERIFY_COMPLETE": 0,
        "INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE": 0,
        "INV_5_TENANT_ISOLATION": 0,
        "INV_6_NO_SELF_ESCALATION": 0,
        "INV_7_BUDGET_CEILING": 0,
    }

    while queue and states_checked < max_states:
        current, depth = queue.popleft()
        states_checked += 1
        if depth > max_depth_reached:
            max_depth_reached = depth
        for k in invariant_checks:
            invariant_checks[k] += 1

        violations = check_invariants(current)
        if violations:
            inv_id, detail = violations[0]
            trace: list[str] = []
            cursor: SystemState | None = current
            while cursor is not None:
                prev, act = parent[cursor]
                trace.append(act)
                cursor = prev
            trace.reverse()
            return {
                "ok": False,
                "states_checked": states_checked,
                "transitions_explored": transitions_explored,
                "violated_invariant": inv_id,
                "violation_detail": detail,
                "counterexample_depth": depth,
                "minimal_counterexample_trace": trace,
            }

        for act, nxt in next_states(current, cfg):
            transitions_explored += 1
            fired_action_prefixes.add(act.split("(", 1)[0])
            if nxt not in parent:
                if len(parent) < max_states:
                    parent[nxt] = (current, act)
                    queue.append((nxt, depth + 1))
                else:
                    dropped_unvisited_successors += 1
                    if first_truncated_depth is None:
                        first_truncated_depth = depth + 1

    is_exhaustive = (len(queue) == 0) and (dropped_unvisited_successors == 0)
    completed_depth = max_depth_reached if is_exhaustive else max(0, (first_truncated_depth or 1) - 1)
    return {
        "ok": True,
        "states_checked": states_checked,
        "transitions_explored": transitions_explored,
        "completed_bfs_depth": completed_depth,
        "max_depth_reached": max_depth_reached,
        "dropped_unvisited_successors": dropped_unvisited_successors,
        "exhaustive": is_exhaustive,
        "bounded_search_truncated": not is_exhaustive,
        "fired_action_kinds": sorted(fired_action_prefixes),
        "invariant_evaluations": invariant_checks,
        "violations": 0,
    }


def run_random_trace_simulation(
    *,
    num_traces: int = 12000,
    steps_per_trace: int = 18,
    seed: int = 20261225,
) -> dict[str, Any]:
    """Run seeded randomized execution traces across the state machine."""
    rng = random.Random(seed)
    cfg = FaultConfig()
    total_steps = 0
    traces_reaching_completion = 0

    for trace_idx in range(num_traces):
        state = initial_state()
        trace = ["INIT"]
        reached_complete = False
        for _ in range(steps_per_trace):
            if any(ms.status == "COMPLETED" for ms in state.missions):
                reached_complete = True
            violations = check_invariants(state)
            if violations:
                inv_id, detail = violations[0]
                return {
                    "ok": False,
                    "traces_completed": trace_idx,
                    "total_steps": total_steps,
                    "violated_invariant": inv_id,
                    "violation_detail": detail,
                    "counterexample_trace": trace,
                }
            succ = next_states(state, cfg)
            if not succ:
                break
            act, state = rng.choice(succ)
            trace.append(act)
            total_steps += 1

        violations = check_invariants(state)
        if violations:
            inv_id, detail = violations[0]
            return {
                "ok": False,
                "traces_completed": trace_idx,
                "total_steps": total_steps,
                "violated_invariant": inv_id,
                "violation_detail": detail,
                "counterexample_trace": trace,
            }

        if any(ms.status == "COMPLETED" for ms in state.missions):
            reached_complete = True
        if reached_complete:
            traces_reaching_completion += 1

    return {
        "ok": True,
        "traces_checked": num_traces,
        "steps_per_trace": steps_per_trace,
        "total_trace_steps": total_steps,
        "traces_reaching_completion": traces_reaching_completion,
        "violations": 0,
    }


def run_fault_injection_selftest(*, max_states: int = DEFAULT_MAX_STATES) -> dict[str, Any]:
    """Run 14/14 fault-injection checks at the EXACT SAME `max_states` bound as the main BFS check!"""
    cases = [
        ("INV_1_EXCLUSIVE_LEASE", "lease_mutex_disabled", FaultConfig(disable_lease_mutex=True)),
        ("INV_1_EXCLUSIVE_LEASE", "lease_fencing_disabled", FaultConfig(disable_lease_fencing=True)),
        ("INV_2_NO_EXPIRED_AUTH", "exec_expiry_disabled", FaultConfig(disable_expiry_check=True)),
        ("INV_2_NO_EXPIRED_AUTH", "complete_expiry_disabled", FaultConfig(disable_complete_expiry_check=True)),
        ("INV_2_NO_EXPIRED_AUTH", "single_use_approval_replay_disabled", FaultConfig(disable_approval_consumption=True)),
        ("INV_3_NO_FAILED_VERIFY_COMPLETE", "verify_gate_disabled", FaultConfig(disable_verify_before_complete=True)),
        ("INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE", "rev_invalidation_disabled", FaultConfig(disable_rev_invalidation=True)),
        ("INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE", "approval_rev_invalidation_disabled", FaultConfig(disable_approval_rev_invalidation=True)),
        ("INV_5_TENANT_ISOLATION", "tenant_isolation_disabled", FaultConfig(disable_tenant_isolation=True)),
        ("INV_6_NO_SELF_ESCALATION", "self_or_peer_escalation_disabled", FaultConfig(disable_self_escalation_guard=True)),
        ("INV_6_NO_SELF_ESCALATION", "requester_approval_binding_disabled", FaultConfig(disable_requester_binding=True)),
        ("INV_7_BUDGET_CEILING", "budget_guard_disabled", FaultConfig(disable_budget_guard=True)),
        ("INV_7_BUDGET_CEILING", "inflight_reservation_accounting_disabled", FaultConfig(disable_reservation_accounting=True)),
        ("INV_7_BUDGET_CEILING", "post_overrun_mission_lock_disabled", FaultConfig(disable_overrun_lock=True)),
    ]
    reports = []
    all_caught = True
    for expected_inv, fault_label, fault_cfg in cases:
        res = run_bfs_model_check(max_states=max_states, faults=fault_cfg)
        caught = (not res["ok"]) and (res.get("violated_invariant") == expected_inv)
        if not caught:
            all_caught = False
        trace = res.get("minimal_counterexample_trace", [])
        reports.append({
            "fault_label": fault_label,
            "expected_invariant": expected_inv,
            "caught": caught,
            "bound_used": max_states,
            "observed_invariant": res.get("violated_invariant"),
            "counterexample_depth": max(0, len(trace) - 1),
            "minimal_counterexample_trace": trace,
        })
    return {"ok": all_caught, "bound_used": max_states, "fault_cases": reports}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SOC Formal Safety State-Machine Verifier")
    parser.add_argument("--max-states", type=int, default=DEFAULT_MAX_STATES)
    parser.add_argument("--traces", type=int, default=12000)
    parser.add_argument("--steps-per-trace", type=int, default=18)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    bfs_report = run_bfs_model_check(max_states=args.max_states)
    trace_report = run_random_trace_simulation(
        num_traces=args.traces,
        steps_per_trace=args.steps_per_trace,
    )
    selftest_report = run_fault_injection_selftest(max_states=args.max_states)

    overall_ok = bfs_report["ok"] and trace_report["ok"] and selftest_report["ok"]
    summary = {
        "ok": overall_ok,
        "bfs_model_check": bfs_report,
        "random_trace_simulation": trace_report,
        "fault_injection_selftest": selftest_report,
    }

    if args.json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        print("=== SOC Formal State-Machine Safety Verification ===")
        if bfs_report["ok"]:
            mode_str = (
                f"exhaustive=true (completed_depth={bfs_report['completed_bfs_depth']})"
                if bfs_report.get("exhaustive")
                else (
                    f"exhaustive=false (bounded BFS cap={args.max_states}, "
                    f"completed_depth={bfs_report['completed_bfs_depth']}, "
                    f"max_depth_reached={bfs_report['max_depth_reached']}, "
                    f"dropped_frontier={bfs_report.get('dropped_unvisited_successors', 0)})"
                )
            )
        else:
            mode_str = f"violated_at_depth={bfs_report.get('counterexample_depth')}"
        print(
            f"BFS Reachable States Checked : {bfs_report['states_checked']} "
            f"(transitions: {bfs_report['transitions_explored']}, {mode_str}, violations: {bfs_report.get('violations', 1)})"
        )
        print(
            f"Randomized Execution Traces  : {trace_report.get('traces_checked', 0)} traces / "
            f"{trace_report.get('total_trace_steps', 0)} steps "
            f"(completed_missions: {trace_report.get('traces_reaching_completion', 0)}, violations: {trace_report.get('violations', 1)})"
        )
        if bfs_report["ok"]:
            print(f"Fired Transition Action Kinds: {', '.join(bfs_report['fired_action_kinds'])}")
            print("Verified Safety Invariants (0 violations):")
            for inv, cnt in bfs_report["invariant_evaluations"].items():
                print(f"  [PASS] {inv}: {cnt} states + {trace_report['traces_checked']} traces verified")
        else:
            print(f"  [FAIL] {bfs_report['violated_invariant']}: {bfs_report['violation_detail']}")
            print(f"         Minimal counterexample: {' -> '.join(bfs_report['minimal_counterexample_trace'])}")

        print(
            f"Fault-Injection Able-to-Fail Self-Test (same cap={args.max_states}): "
            f"{'PASS (14/14 minimal counterexamples caught)' if selftest_report['ok'] else 'FAIL'}"
        )
        for fc in selftest_report["fault_cases"]:
            mark = "PASS" if fc["caught"] else "FAIL"
            trace_str = " -> ".join(fc["minimal_counterexample_trace"])
            print(
                f"  [{mark}] {fc['expected_invariant']} [{fc['fault_label']}] "
                f"({len(fc['minimal_counterexample_trace'])-1} steps): {trace_str}"
            )

    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
