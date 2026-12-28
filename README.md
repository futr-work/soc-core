# soc-core

**Generic, executable Systems Operations Center (SOC) Core** — six Draft 2020-12 JSON Schema contracts, a separated trust-boundary policy & reservation engine, a bounded formal state-machine safety verifier (`45,000` BFS states + `12,000` traces + `14/14` fault-injection proofs), and a cold-start Walk Test harness.

Zero vendor, host, principal, or domain coupling.

## Contracts (`schemas/soc/*.v1.schema.json`)

1. `policy.v1` — Principals, roles, resources, action catalog, mission budget ledgers & atomic reservations, single-use requester-bound approvals, attenuated delegations, and untrusted-input airgaps.
2. `worldview-node.v1` — Object/process dependency graph with `effects.hits` / `does_not_hit`, freshness-bounded operational status, and epistemic decision provenance.
3. `context-pack.v1` — Stage-scoped Interpretable Context Methodology (ICM) contracts with mandatory `do_not_read_globs` exclusions and token/cost budgets.
4. `playbook.v1` — Acyclic step DAGs across 10 operational categories, immutable optimization `frozen_eval`, and multi-worktree Arena rules.
5. `verification-contract.v1` — Tamper-evident verification discovery & SemVer revision contracts backed by an external prior-verification store.
6. `correction-rule.v1` — 9-level structural learning hierarchy rejecting prose-only rules without a digest-bound human exception.

## Quickstart

```bash
python3 -m pip install -r requirements.txt

# 1. Run all 80 valid + adversarial contract fixtures
python3 scripts/soc_contracts.py suite

# 2. Run the bounded formal safety verifier (45k BFS states + 12k traces + 14 fault injections)
python3 scripts/soc_formal_verifier.py

# 3. Run the dual-tenant cold-start Walk Test harness
python3 scripts/soc_walk_test.py

# 4. Run the full unittest suite
python3 -m unittest tests.test_soc_architecture tests.test_soc_schema_registry -v

# 5. Evaluate a separated policy request (dry-run or --commit)
python3 scripts/soc_contracts.py evaluate-policy --policy policy.json --request request.json --json

# 6. Verify a Red-to-Green evidence receipt (urn:soc:receipt:red-to-green.v1)
python3 scripts/soc_contracts.py verify-red-green-receipt receipt.json --json
```

Or install as a Python package (`soc-contracts`, `soc-formal-verifier`, `soc-walk-test` entrypoints):

```bash
python3 -m pip install .
```

## Architecture

See [docs/architecture/soc-core-architecture.md](docs/architecture/soc-core-architecture.md) for the full normative specification and the seven model-checked safety invariants.
