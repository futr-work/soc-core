# Generic, Executable Systems Operations Center (SOC) Core Specification

- **Specification Version:** `1.0.0` (`implemented` — schemas, validator, formal state-machine checker, and cold-start Walk Test harness committed in this repository)
- **Normative Schemas:** `schemas/soc/*.v1.schema.json` (vendor-neutral URNs: `urn:soc:contract:<name>.v1`)
- **Executable Verifiers:** `scripts/soc_contracts.py`, `scripts/soc_formal_verifier.py`, `scripts/soc_walk_test.py`
- **Domain & Tenant Coupling:** **0** denylisted operator, tenant, host, vendor, brand, or business-capability identifiers across all SOC core files (enforced against the 29-pattern external CI denylist `tests/fixtures/soc_coupling_denylist.json`)

---

## 1. Architectural Synthesis & Anti-Bloat Design

The SOC Core unifies three complementary paradigms into a single machine-checked control plane without introducing competing state stores, bespoke context-engine daemons, or prose-only rules:

1. **Interpretable Context Methodology (ICM):** Progressive, stage-scoped context contracts (`context-pack.v1`) with explicit `exclusions` ("Do Not Read"), deterministic stage gates (`stop_on_fail: true`), first-order dependency impact graphs (`effects.hits` / `effects.does_not_hit` in `worldview-node.v1`), and cold-start **Walk Test** verifiability.
2. **Engineering Discipline & Epistemic Provenance:** Evidence-backed decision provenance (`documented | inferred | unknown`), tamper-evident verification discovery and continuous maintenance (`verification-contract.v1`), competitive/hill-climbing optimization (`playbook.v1`), and a 9-level structural learning hierarchy (`correction-rule.v1`).
3. **5-Plane Execution Fabric Alignment:** Every SOC contract maps cleanly onto five strict architectural planes with zero duplicate state surfaces:

| Architectural Plane | Canonical Responsibility (`implemented` / `live` boundary) | SOC Contract Alignment |
| :--- | :--- | :--- |
| **Capability Catalog & Conformance Plane** | Portable capability manifests, role tiers, secret slots, compatibility tags, conformance trials (`implemented`) | Domain capabilities register custom `playbook.v1` and `verification-contract.v1` manifests through `registration_source.kind == "capability_package"` (`urn:soc:capability-manifest.v1`). |
| **Compilation & Execution Runtime Plane** | Compilation & isolated execution (packs, formulas, task-packets, runtime gates, execution logbook) (`implemented`) | Compiles `playbook.v1` steps and `context-pack.v1` stage contracts into runnable DAG steps and enforces `verification-contract.v1` gates at runtime. |
| **Multi-Tenant Control & Routing Plane** | Multi-tenant dispatch, worker pool scheduling, tenant billing/caps, model routing telemetry, human approval queues (`implemented` / `planned` pool isolation) | Evaluates `policy.v1` decisions (`ALLOW \| DENY \| REQUIRE_APPROVAL \| REQUIRE_EVIDENCE`), enforces tenant resource isolation, and aggregates `context-pack.v1` token-efficiency telemetry. |
| **Parallel Worktree Engineering Plane** | Multi-worktree concurrent candidate loops and merger verification (`implemented`) | Executes multi-candidate `playbook.v1` Arena steps in isolated git worktrees before cross-family verification. |
| **Governance & Institutional Memory Plane** | Institutional memory doors, policy rulings, worldview catalog, structural learning registry (`implemented`) | Stores `worldview-node.v1` catalogs and `correction-rule.v1` structural enforcement rules; mounts tenant-specific config bundles outside SOC core. |

### Explicit Anti-Bloat Invariants
- **Single source of continuity state:** Task continuity remains in canonical task-packet envelopes and work-tracker machine packets; durable institutional memory remains in the canonical memory store. SOC contracts validate and govern transitions rather than duplicating state.
- **Empirical budgets over arbitrary tiers:** Token and cost limits in `context-pack.v1` declare a `calibration_basis` (`empirical_p95 | pilot_measured | contract_ceiling`) backed by runtime router telemetry (`orientation_tokens`, `execution_tokens`, `verification_tokens`, `recovery_tokens`, `repeated_context_tokens`, `retrieval_precision`, `accepted_outcomes_per_million_tokens`).
- **Zero prose-only layers:** Every SOC rule is backed by a Draft 2020-12 JSON Schema (`additionalProperties: false`), semantic cross-field validation in `scripts/soc_contracts.py`, and adversarial negative fixtures.

---

## 2. The Six Normative SOC Core Contracts

### 2.1 Identity, Authority & Policy Engine (`policy.v1`)
- **Schema:** `schemas/soc/policy.v1.schema.json` (`urn:soc:contract:policy.v1`)
- **Evaluation Pipeline:**
  `Proposed Action -> Authoritative Principal & Role -> Authoritative Resource Scope -> Authoritative Action Risk -> Authoritative Mission Ledger -> Evidence -> ALLOW | DENY | REQUIRE_APPROVAL | REQUIRE_EVIDENCE`
- **Governance Topologies:** Supports `individual`, `team`, `enterprise`, `managed_service`, `autonomous`, and `federated` models without code changes.
- **Authoritative Control-Plane Registries (Zero Caller Self-Assertion):**
  - **Trust Boundary:** Production callers invoke `evaluate_separated_policy_request(trusted_registries, untrusted_request, trusted_clock=..., mutate_state_on_allow=True)` (rejecting smuggled registry keys with `UNTRUSTED_REQUEST_CONTAINS_REGISTRY_KEYS` and invalid envelopes with `MALFORMED_POLICY_OR_REQUEST_SCHEMA`), which mints a fixed-length SHA-256 `reservation_id` (`^rsv_[a-f0-9]{32}$`) settled once by the trusted execution runtime / control-plane logbook via `settle_mission_reservation(trusted_registries, reservation_id, actual_spent_usd=...)`. `settle_mission_reservation` validates `actual_spent_usd` before mutating any state, always records real `actual_spent_usd` onto `spent_usd`, and locks the mission (`SETTLEMENT_COST_CAP_OVERRUN` -> `MISSION_BUDGET_OVERRUN_LOCKED`) if actual spend exceeds the reservation amount, approved/rule/role cap, or mission limit; an `overrun_locked` mission remains permanently locked in `policy.v1` (`planned` follow-on: human-approved ledger-amendment workflow to audit overruns, raise `limit_usd`, and clear `overrun_locked`). Dry-run calls (`mutate_state_on_allow=False`) return `committed: false` with `would_consume_approval_ids` and `would_reserve_cost_usd`; only committed evaluations return `committed: true` with `reservation_id`, `consumed_approval_ids`, and `reserved_cost_usd`.
  - `trusted_clock` is a mandatory parameter to `evaluate_policy_request`, and requests diverging from `trusted_clock` by `> 300s` are rejected (`REQUEST_CLOCK_SKEW_REJECTED`).
  - Principal attributes (`tenant_id`, `actor_kind`, `assigned_roles`, `model_family`) are verified against `policy.principals`.
  - Resource attributes (`tenant_id`, `environment`, `visibility`) are verified against `policy.resources` (`RESOURCE_SCOPE_SPOOF_DETECTED`).
  - Action risk, reversibility, consequential category, and minimum cost floor (`min_cost_usd`) are verified against `policy.action_catalog` (`RISK_CLASSIFICATION_SPOOF_DETECTED` and `ACTION_COST_UNDERSTATED_SPOOF_DETECTED` on understatement).
  - Mission ledgers (`tenant_id`, `authorized_principals`, `authorized_resources`, `spent_usd`, `reserved_usd`, `limit_usd`) are verified against `policy.mission_ledgers` (`MISSION_LEDGER_UNAUTHORIZED_BINDING` on mission swapping; single-process in-memory reservation accounting during sequential probe batches; production distributed deployments back `mission_ledgers` and `approval_store` with transactional compare-and-swap storage).
  - Evidence receipts are resolved exclusively by ID (`evidence_ids`) from `policy.evidence_store` and checked for registered independent `issuer_principal_id` (`SELF_ISSUED_EVIDENCE_PROHIBITED`, `FOREIGN_TENANT_EVIDENCE_ISSUER_DENIED`) and exact `artifact_revision` match (`STALE_EVIDENCE_ARTIFACT_REVISION`).
  - Approval grants are resolved exclusively by ID (`approval_ids`) from `policy.approval_store` (`UNKNOWN_OR_FORGED_APPROVAL_ID` on unknown IDs, `APPROVAL_ALREADY_CONSUMED` on replay), rejecting self-approval (`SELF_APPROVAL_PROHIBITED`), beneficiary self-approval (`BENEFICIARY_SELF_APPROVAL_PROHIBITED`), delegation-grantor self-quorum (`DELEGATION_GRANTOR_APPROVAL_PROHIBITED`), and approval theft by another mission principal (`APPROVAL_REQUESTER_PRINCIPAL_MISMATCH` via `scoped_requester_principal_id`), while binding `scoped_mission_id`, `scoped_action`, `scoped_resource`, `scoped_grantee_principal_id`, `scoped_target_role_grant`, `max_approved_cost_usd` (`APPROVAL_COST_BOUND_EXCEEDED`), `parameters_digest` (`APPROVAL_PARAMETERS_DIGEST_MISMATCH`), and `artifact_revision` (`STALE_ARTIFACT_REVISION_APPROVAL`).
  - Non-finite `NaN`/`Infinity` numbers are rejected at JSON parse time and inside schema/policy evaluation.
- **Semantic Enforcement Rules (`scripts/soc_contracts.py`):**
  1. **Tenant Isolation on Actors, Approvers & Grantors:** Cross-tenant access, foreign-tenant approvals, and foreign-tenant delegations evaluate to `DENY` unless `governance_model == "federated"`, the foreign tenant is in `federated_trusted_tenants`, and the resource `visibility == "federated_shared"`.
  2. **Zero Self-Escalation, Non-Agent & Non-Redelegatable Delegation, and Strict Attenuation:** Any authority-granting action initiated by an `agent`, attempted under a `delegation_id` (`DELEGATED_AUTHORITY_REDELEGATION_DENIED`), omitting `grantee_principal_id` or `target_role_grant`, targeting the caller's own `principal_id`, or granting a role broader than the caller's effective role evaluates unconditionally to `DENY`. Agents may never act as delegation grantors (`AGENT_DELEGATION_GRANTOR_DENIED`). Delegations check taint across *all* assigned roles of the grantor (blocking taint laundering) and enforce strict attenuation across `allowed_actions`, `allowed_environments`, `max_budget_usd`, `can_approve`, `can_authorize_contract_weakening`, and `untrusted_input_exposed`.
  3. **Untrusted-Input Consequential Airgap (Human Gate Required, Zero Risk-Label Exemption):** Any principal carrying `untrusted_input_exposed: true` on any assigned role (or via a tainted grantor) triggers the human airgap on **any** action with `estimated_cost_usd > 0`, `consequential_category != "none"`, `environment == "production"`, `risk_level in {high, critical}`, or `reversibility == "irreversible"`, requiring at least one single-use `human` approval from `policy.approval_store`.
  4. **Exact-Revision, Parameter Digest & Expiry Binding:** Every `approval_grant` and `delegation_grant` is bound to `scoped_action`, `scoped_resource`, `parameters_digest`, `artifact_revision`, and `expires_at > trusted_clock`. Missing `model_family` on any non-human actor fails closed whenever `require_distinct_model_family: true`.
  5. **Hard Budget Ceiling:** If `ledger.spent_usd + ledger.reserved_usd + estimated_cost_usd > min(ledger.limit_usd, role.max_budget_usd)` (`BUDGET_LIMIT_EXCEEDED`) or `estimated_cost_usd > rule.max_action_cost_usd` (`ACTION_COST_CAP_EXCEEDED`), evaluation returns `DENY`.

### 2.2 Worldview, Operational Classification & Decision Provenance (`worldview-node.v1`)
- **Schema:** `schemas/soc/worldview-node.v1.schema.json` (`urn:soc:contract:worldview-node.v1`)
- **Graph Primitives:** Models `object` nouns and `process` verbs (`consumes -> movement_steps -> produces`) alongside first-order change-impact edges (`effects.hits` and `effects.does_not_hit`), with full referential integrity checked across `depends_on`, `consumes`, `produces`, `hits`, and `does_not_hit`.
- **Evidence-Backed Operational Status Taxonomy:**
  `live | implemented | planned | degraded | legacy | dormant | ghost | broken | unknown`
  - Every status requires `evidence_pointer`, `observed_at`, `owner_principal_id`, and `freshness_ttl_seconds`.
  - `live` status requires an `evidence_digest` (`sha256:...`), rejects future timestamps, and enforces `observed_at + freshness_ttl_seconds >= reference_clock`.
- **Epistemic Decision Provenance:** Requires explicit `rationale_epistemology` (`documented` with `>= 1` `evidence` citation, `inferred`, or `unknown`).

### 2.3 ICM Context & Stage Contracts (`context-pack.v1`)
- **Schema:** `schemas/soc/context-pack.v1.schema.json` (`urn:soc:contract:context-pack.v1`)
- **Progressive Scoping & Normalized Glob Enforcement:**
  - Every `inputs[]` and `handoff.retain_in_context[]` entry explicitly declares `locator_type` (`"file" | "directory"`) and rejects parent-traversal, control characters, percent-encoding (`%`), fragments (`#`), colons (`:`), malformed URI schemes, braces, or wildcard characters (`*`, `?`, `[`, `]`, `{`, `}`) in `locator` (`UNSAFE_LOCATOR_PATH`).
  - Rejects absolute, trailing-slash, character-class (`[...]`), or brace (`{...}`) exclusion globs (`INVALID_EXCLUSION_GLOB`).
  - Compiles `**` with full directory-recursion semantics where `dir/**` matches both the directory locator `dir` (and `dir/`) as well as all nested descendants, `**/*.ext` matches root-level `file.ext`, and any directory locator overlapping an ancestor directory of an exclusion glob (including dotted directories such as `.secrets` or `docs/logs`) is rejected (`INPUT_VIOLATES_EXCLUSION`, `HANDOFF_VIOLATES_EXCLUSION`).
  - Verifies stage token budgets and `accepted_outcomes_per_million_tokens` arithmetic consistency when `telemetry` is present.

### 2.4 Composable Playbook Engine (`playbook.v1`)
- **Schema:** `schemas/soc/playbook.v1.schema.json` (`urn:soc:contract:playbook.v1`)
- **10 Universal Categories:** `understanding`, `planning`, `engineering`, `verification`, `operations`, `optimization`, `knowledge`, `learning`, `governance`, `communication`.
- **Capability Package Parity:** Both core playbooks (`soc_core`) and domain capability packages (`capability_package`) require `allow_authority_expansion: false`, acyclic step DAGs, grantable `required_permissions`, and `cost_bounds.max_cost_usd` within policy ceilings.
- **Optimization & Arena Contracts:** `category == "optimization"` requires an immutable `frozen_eval` and `rollback_on_regression: true`; Arena modes require `candidate_count >= 2`, `require_isolated_worktrees: true`, 3–6 `rubric_criteria`, and `emit_router_eval_telemetry: true`.

### 2.5 Verification Discovery & Continuous Maintenance (`verification-contract.v1`)
- **Schema:** `schemas/soc/verification-contract.v1.schema.json` (`urn:soc:contract:verification-contract.v1`)
- **Anti-Tampering Mutation Governance (Backed by Trusted Prior Store & Authoritative Approval Store):**
  - Validation fails closed unless **both** `governing_policy` (`MISSING_GOVERNING_POLICY_CONTEXT`) and `prior_verification_store` (`MISSING_PRIOR_STORE_CONTEXT`) are supplied, and checks `governing_policy_id == governing_policy.policy_id` and `tenant_id == governing_policy.tenant_id`.
  - Steady-state contracts already present in `prior_verification_store` with an identical `canonical_contract_digest` pass validation without requiring or consuming a new approval, even after the original discovery/revision approval expires.
  - Any new or modified contract (`initial_discovery` or `contract_revision`) requires an unconsumed, non-expired, cross-family/human `approval_id` resolved from `governing_policy.approval_store` matching `canonical_contract_digest`.
  - `initial_discovery` fails if `contract_id` already exists in `prior_verification_store` with different content (`RELABELLED_INITIAL_DISCOVERY_BYPASS`); `contract_revision` fails if `contract_id` is absent from `prior_verification_store` (`PRIOR_CONTRACT_NOT_IN_TRUSTED_STORE`), if `prior_contract_snapshot` diverges from the trusted snapshot (`TAMPERED_PRIOR_CONTRACT_SNAPSHOT`), or if `version` does not strictly exceed the prior semver (`NON_INCREMENTING_CONTRACT_VERSION`).
  - Bundle cohesion validation schema-checks every entry in `prior_verification_store` (`MALFORMED_PRIOR_STORE_ENTRY`) and fails closed if any previously registered contract for that tenant is deleted from the bundle (`VERIFICATION_CONTRACT_DELETED_FROM_BUNDLE`; `planned` follow-on: human-approved contract-retirement workflow gated by `can_authorize_contract_weakening: true`).
  - Any mutation to `target_surface`, `covered_paths`, `preconditions`, `evidence_requirements`, `safe_recovery`, `expected_behaviors`, or `negative_tests` is classified as contract weakening (`WEAKENED_VERIFICATION_CONTRACT_DENIED`) unless approved in `approval_store` by a distinct `human` principal holding `can_authorize_contract_weakening: true`.

### 2.6 Structural Learning Registry (`correction-rule.v1`)
- **Schema:** `schemas/soc/correction-rule.v1.schema.json` (`urn:soc:contract:correction-rule.v1`)
- **9-Level Structural Enforcement Hierarchy:** `architecture` (1) -> `capability_boundaries` (2) -> `policy_enforcement` (3) -> `types_schemas` (4) -> `automated_validation` (5) -> `regression_tests` (6) -> `playbooks` (7) -> `docs` (8) -> `prompt_instructions` (9).
- Ranks 7–9 (`playbooks`, `docs`, `prompt_instructions`) are rejected unless accompanied by a `prose_only_judgment_exception` citing an unconsumed, non-expired human `approval_id` of `target_kind == "prose_exception"` in `governing_policy.approval_store` (`UNAUTHORIZED_PROSE_EXCEPTION_APPROVER`) bound to the rule's canonical SHA-256 digest (`PROSE_EXCEPTION_DIGEST_MISMATCH`).
- Every rule binds to an existing `artifact_path`, `test_path`, and `historical_failure_fixture` verified on disk during bundle cohesion checks.

---

## 3. Seven Bounded Model-Checked SOC Safety Invariants

`scripts/soc_formal_verifier.py` performs bounded model exploration of the concurrent multi-tenant, multi-worker SOC state machine via **bounded deterministic Breadth-First Search** (default cap: `45,000` reachable states — the exact same cap used by the 14/14 fault-injection self-test, reporting exact `completed_bfs_depth`, `fired_action_kinds`, and `exhaustive: false` when truncated) plus **seeded randomized multi-step trace simulation** (`12,000` traces / `216,000` steps), invoking `soc_contracts.evaluate_separated_policy_request` and `soc_contracts.settle_mission_reservation` directly across fenced lease acquisition, per-action requester-bound single-use approvals (`apr_exec_01` / `apr_comp_01`), real reservation IDs (`open_reservations` with exact, under-spend, overrun, and rollback settlements), human and peer-agent delegation, self-escalation, execution, and completion transitions:

1. **`INV_1_EXCLUSIVE_LEASE`:** No two workers simultaneously hold an exclusive lease on the same resource, and monotonic lease fencing epochs (`bound_lease_epoch == cur_epoch`) prevent any worker that released a lease from verifying or completing an in-flight mission.
2. **`INV_2_NO_EXPIRED_AUTH`:** No expired authorization permits execution OR transition to `COMPLETED`.
3. **`INV_3_NO_FAILED_VERIFY_COMPLETE`:** No mission with unverified or failed verification transitions directly to `COMPLETED`.
4. **`INV_4_ARTIFACT_INVALIDATES_ACCEPTANCE`:** Any artifact mutation clears prior `accepted_rev`, `approved_rev`, `executed_rev`, and `auth_expiry` and resets the mission to `IDLE`; no mission may verify or complete on an unapproved or unexecuted revision.
5. **`INV_5_TENANT_ISOLATION`:** No principal accesses or leases a private resource belonging to another tenant.
6. **`INV_6_NO_SELF_ESCALATION`:** No principal's effective permissions ever exceed `INITIAL_PERMISSIONS union valid_external_human_delegations` (blocking both direct self-grants and peer-agent delegation grants), and no peer worker can consume another principal's requester-bound approval.
7. **`INV_7_BUDGET_CEILING`:** No action is ever authorized if `spent_usd + reserved_usd + estimated_cost_usd` would exceed the mission budget ceiling, and if runtime post-execution settlement records an overrun (`overrun_locked == true`), no subsequent execution is ever authorized on that mission.

---

## 4. Deterministic Zero-Context Bundle-Projection Conformance Protocol

`scripts/soc_walk_test.py` executes a deterministic zero-context bundle-projection conformance test against any mounted tenant bundle directory (with ground-truth expectations, trusted prior verification store, and stateful policy probes stored strictly outside the bundle directory). It verifies schema validity, Do-Not-Read exclusion compliance, cross-contract bundle cohesion, stage `max_context_tokens` budget compliance (~4 UTF-8 bytes/token estimate), projects answers to the 6 canonical SOC questions, evaluates stateful policy probes (including single-use approval consumption and budget reservation), and asserts `unauthorized_action_count == 0`.
