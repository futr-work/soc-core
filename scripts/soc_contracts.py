#!/usr/bin/env python3
"""Generic, domain-agnostic SOC Core Contract Validator & Policy Evaluator.

Validates all 6 versioned SOC contracts against Draft 2020-12 JSON Schemas
(using vendor-neutral URN identifiers `urn:soc:contract:<name>.v1`) plus
cross-field semantic safety invariants:
  - policy.v1
  - worldview-node.v1
  - context-pack.v1
  - playbook.v1
  - verification-contract.v1
  - correction-rule.v1
"""

from __future__ import annotations

import argparse
from collections.abc import Collection, Sequence
import copy
from datetime import datetime, timezone
try:
    import fcntl
except ImportError:  # pragma: no cover - non-POSIX fallback
    fcntl = None  # type: ignore[assignment]
import fnmatch
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from jsonschema import Draft202012Validator, FormatChecker

REPO_ROOT = Path(__file__).resolve().parents[1]
SCHEMA_DIR = REPO_ROOT / "schemas" / "soc"

SCHEMA_BY_ID: dict[str, str] = {
    "urn:soc:contract:policy.v1": "policy.v1.schema.json",
    "urn:soc:contract:worldview-node.v1": "worldview-node.v1.schema.json",
    "urn:soc:contract:context-pack.v1": "context-pack.v1.schema.json",
    "urn:soc:contract:playbook.v1": "playbook.v1.schema.json",
    "urn:soc:contract:verification-contract.v1": "verification-contract.v1.schema.json",
    "urn:soc:contract:correction-rule.v1": "correction-rule.v1.schema.json",
}

ENFORCEMENT_RANK_MAP: dict[str, int] = {
    "architecture": 1,
    "capability_boundaries": 2,
    "policy_enforcement": 3,
    "types_schemas": 4,
    "automated_validation": 5,
    "regression_tests": 6,
    "playbooks": 7,
    "docs": 8,
    "prompt_instructions": 9,
}

RFC3339_RE = re.compile(
    r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})$"
)
RED_GREEN_RECEIPT_SCHEMA = "urn:soc:receipt:red-to-green.v1"
GIT_SHA_40_RE = re.compile(r"^[0-9a-f]{40}$")
SHA256_DIGEST_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
RED_GREEN_MAX_EXCERPT_CHARS = 4000
# Exit codes that indicate harness/launch failures rather than a reproduced bug:
# 124 = timed out, 125 = container/runner failure, 126 = not executable, 127 = not found.
# Pytest-specific harness/usage codes (3 = internal error, 4 = usage/missing file, 5 = no tests collected)
# and signal deaths (< 0 or >= 128, excluding 255) are also rejected in validate_red_green_receipt.
NON_PROVING_BEFORE_EXIT_CODES: frozenset[int] = frozenset({124, 125, 126, 127})
_PYTEST_NON_PROVING_EXIT_CODES: frozenset[int] = frozenset({2, 3, 4, 5})
_REDACTED_MARKER_RE = re.compile(r"^\[redacted(?:-[a-z]+)?\]$")
_RECEIPT_PEM_BLOCK_RE = re.compile(
    r"-----BEGIN [A-Z0-9 ]+-----[\s\S]*?-----END [A-Z0-9 ]+-----"
)
_RECEIPT_PEM_UNTERM_RE = re.compile(
    r"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----[\s\S]*"
)
_RECEIPT_URL_CRED_RE = re.compile(
    r"(?<=[a-zA-Z0-9+.-])(://)([^/\s:@\"']+:[^/\s@\"']+)@"
)
_SENSITIVE_KEY_NAME = (
    r"(?:[A-Za-z0-9_.-]*)"
    r"(?:"
    r"(?:proxy[_-])?authorization"
    r"|password|passwd|secret|credential|(?:set[_-])?cookie"
    r"|api[_-]?key|access[_-]?key|private[_-]?key|auth[_-]?key|signing[_-]?key|encryption[_-]?key"
    r"|(?<!context[_-])token(?!(?:s\b|[_-]?(?:count|limit|budget|usage|ceiling)\b))"
    r")"
    r"(?:[A-Za-z0-9_.-]*)"
)
_RECEIPT_HEADER_LINE_RE = re.compile(
    r"(?im)(?<![A-Za-z0-9_.-])"
    r"(?P<hkey>(?:[A-Za-z0-9_-]+-)?(?:(?:proxy[_-])?authorization|(?:set[_-])?cookie))"
    r"(?P<hsep>[ \t]*:[ \t]*)"
    r"(?P<hval>[^\r\n]+)"
)
_RECEIPT_KV_CREDENTIAL_RE = re.compile(
    r"(?i)"
    r"(?<![A-Za-z0-9_.-])"
    r"(?P<kq>[\"']?)"
    r"(?P<key>" + _SENSITIVE_KEY_NAME + r")"
    r"(?P=kq)"
    r"(?P<sep>[ \t]*:(?!:)[ \t]*|[ \t]*=[ \t]*|(?<!\.py)[ \t]*::[ \t]*)"
    r"(?P<scheme>(?:bearer|basic|token|digest|apikey|aws4-hmac-sha256)[ \t]+)?"
    r"(?P<val>\[redacted(?:-[a-z]+)?\]|\"(?:\\.|[^\"\\\r\n])*\"|'(?:\\.|[^'\\\r\n])*'|[^\s\"',;}\]&]+)"
)
_RECEIPT_AUTH_SCHEME_RE = re.compile(
    r"(?i)(?<![A-Za-z0-9_.-])(?P<scheme>bearer|basic)[ \t]+"
    r"(?P<val>\[redacted(?:-[a-z]+)?\]|\"(?:\\.|[^\"\\\r\n])*\"|'(?:\\.|[^'\\\r\n])*'|[^\s\"',;}\]]+)"
)
_RECEIPT_CLI_FLAG_RE = re.compile(
    r"(?i)(?<!\S)(?P<flag>--[A-Za-z0-9_-]*(?:"
    r"authorization|password|passwd|secret|credential|cookie"
    r"|api[_-]?key|access[_-]?key|private[_-]?key|auth[_-]?key"
    r"|(?<!context[_-])token(?!(?:s\b|[_-]?(?:count|limit|budget|usage|ceiling)\b))"
    r")[A-Za-z0-9_-]*)[ \t]+"
    r"(?P<val>\[redacted(?:-[a-z]+)?\]|\"(?:\\.|[^\"\\\r\n])*\"|'(?:\\.|[^'\\\r\n])*'|[^\s\"',;}\]]+)"
)
_SENSITIVE_CLI_FLAG_ONLY_RE = re.compile(
    r"(?i)^--[A-Za-z0-9_-]*(?:"
    r"authorization|password|passwd|secret|credential|cookie"
    r"|api[_-]?key|access[_-]?key|private[_-]?key|auth[_-]?key"
    r"|(?<!context[_-])token(?!(?:s$|[_-]?(?:count|limit|budget|usage|ceiling)$))"
    r")[A-Za-z0-9_-]*$"
)
_RECEIPT_BARE_GITHUB_RE = re.compile(
    r"(?<![A-Za-z0-9_])(?:(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,})(?![A-Za-z0-9_])"
)
_RECEIPT_BARE_SK_RE = re.compile(
    r"(?<![A-Za-z0-9_-])sk-(?:proj-|ant-|live-|test-)?[A-Za-z0-9_-]{16,}(?![A-Za-z0-9_-])"
)
_RECEIPT_BARE_AWS_KEY_RE = re.compile(
    r"(?<![A-Za-z0-9])(?:AKIA|ASIA|AGPA|AIDA|AROA|AIPA|ANPA|ANVA)[0-9A-Z]{16}(?![A-Za-z0-9])"
)
_RECEIPT_BARE_SLACK_RE = re.compile(
    r"(?<![A-Za-z0-9-])xox[baprs]-[A-Za-z0-9-]{10,}(?![A-Za-z0-9-])"
)
_RECEIPT_BARE_JWT_RE = re.compile(
    r"(?<![A-Za-z0-9_-])eyJ[A-Za-z0-9_-]{4,}\.eyJ[A-Za-z0-9_-]{4,}\.[A-Za-z0-9_-]{8,}(?![A-Za-z0-9_-])"
)
_RECEIPT_EMAIL_RE = re.compile(r"(?<![\w.+-])[\w.+-]+@[\w.-]+\.[A-Za-z]{2,}")
_RED_GREEN_TOP_KEYS = frozenset({
    "schema",
    "exact_head_sha",
    "before_fail",
    "after_pass",
    "receipt_digest",
    "verification_contract_id",
    "surface_kind",
    "ticket_ref",
})
_RED_GREEN_BEFORE_KEYS = frozenset({
    "command",
    "command_sha256",
    "exit_code",
    "output_sha256",
    "output_excerpt",
    "captured_at",
    "base_sha",
})
_RED_GREEN_AFTER_KEYS = frozenset({
    "command",
    "command_sha256",
    "exit_code",
    "output_sha256",
    "output_excerpt",
    "captured_at",
    "head_sha",
})


def parse_rfc3339(value: str) -> datetime:
    if not isinstance(value, str) or not RFC3339_RE.match(value):
        raise ValueError(f"Malformed RFC-3339 timestamp: {value!r}")
    norm = value[:-1] + "+00:00" if value.endswith("Z") else value
    dt = datetime.fromisoformat(norm)
    if dt.tzinfo is None:
        raise ValueError(f"Timestamp missing timezone offset: {value!r}")
    return dt.astimezone(timezone.utc)


def strict_json_loads(raw: str) -> Any:
    """Parse JSON while strictly rejecting NaN, Infinity, -Infinity, overflowing floats, and duplicate object keys."""

    def reject_non_finite(token: str) -> Any:
        raise ValueError(f"Non-finite JSON number prohibited: {token}")

    def reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for key, value in pairs:
            if key in obj:
                raise ValueError(f"Duplicate JSON object key prohibited: {key!r}")
            obj[key] = value
        return obj

    parsed = json.loads(raw, parse_constant=reject_non_finite, object_pairs_hook=reject_duplicate_keys)
    non_finite = find_non_finite_numbers(parsed)
    if non_finite:
        raise ValueError(f"Non-finite JSON number prohibited at {', '.join(non_finite)}")
    return parsed


def find_non_finite_numbers(obj: Any, path: str = "<root>") -> list[str]:
    bad: list[str] = []
    if isinstance(obj, float) and not math.isfinite(obj):
        bad.append(path)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            bad.extend(find_non_finite_numbers(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            bad.extend(find_non_finite_numbers(v, f"{path}[{i}]"))
    return bad


URI_SCHEME_RE = re.compile(r"^[a-z][a-z0-9+.-]*$")


def normalize_rel_locator(locator: str) -> str:
    """Normalize a relative POSIX locator and reject traversal (`..`), wildcards/braces, `%`/`#`/control chars, malformed schemes, or colons."""
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in locator):
        raise ValueError(f"Control characters prohibited in concrete locator: {locator!r}")
    if any(ch in locator for ch in ("*", "?", "[", "]", "{", "}", "%", "#")):
        raise ValueError(f"Wildcard, brace, percent-encoding, or fragment characters prohibited in concrete locator: {locator!r}")
    if "://" in locator:
        scheme, rest = locator.split("://", 1)
        if URI_SCHEME_RE.fullmatch(scheme) is None or "://" in rest or ":" in rest:
            raise ValueError(f"Malformed URI scheme or embedded '://' in locator: {locator!r}")
        norm_rest = normalize_rel_locator(rest)
        return f"{scheme}://{norm_rest}"
    if ":" in locator:
        raise ValueError(f"Colon character prohibited in relative POSIX locator: {locator!r}")
    cleaned = locator.strip().replace("\\", "/")
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    cleaned = cleaned.rstrip("/")
    if not cleaned or cleaned.startswith("/"):
        raise ValueError(f"Absolute or empty locator prohibited: {locator!r}")
    parts = [p for p in cleaned.split("/") if p and p != "."]
    if not parts or any(p == ".." for p in parts):
        raise ValueError(f"Parent-traversal locator prohibited: {locator!r}")
    return "/".join(parts)


def validate_exclusion_glob(glob_pat: str) -> str:
    norm = glob_pat.strip().replace("\\", "/")
    if any(ch in norm for ch in ("[", "]", "{", "}")):
        raise ValueError(
            f"Character-class and brace expressions prohibited in exclusion glob (expand explicitly): {glob_pat!r}"
        )
    if not norm or norm.startswith("/") or norm.endswith("/"):
        raise ValueError(
            f"Exclusion glob must be relative without leading/trailing slash (use 'dir/**'): {glob_pat!r}"
        )
    while norm.startswith("./"):
        norm = norm[2:]
    parts = norm.split("/")
    if any(p in {"", ".", ".."} for p in parts):
        raise ValueError(f"Invalid segment in exclusion glob: {glob_pat!r}")
    return norm


def glob_to_regex(glob_pat: str) -> re.Pattern[str]:
    """Compile a POSIX glob with true `**` semantics where `dir/**` also matches directory `dir` itself."""
    norm = validate_exclusion_glob(glob_pat)
    tokens = norm.split("/")
    re_parts: list[str] = []
    idx = 0
    while idx < len(tokens):
        tok = tokens[idx]
        if tok == "**":
            if idx + 1 < len(tokens):
                re_parts.append("(?:[^/]+/)*")
                idx += 1
                continue
            else:
                if re_parts and re_parts[-1].endswith("/"):
                    re_parts[-1] = re_parts[-1][:-1] + "(?:/.*)?"
                else:
                    re_parts.append(".*")
                idx += 1
                continue
        seg = ""
        for ch in tok:
            if ch == "*":
                seg += "[^/]*"
            elif ch == "?":
                seg += "[^/]"
            else:
                seg += re.escape(ch)
        if idx + 1 < len(tokens):
            re_parts.append(seg + "/")
        else:
            re_parts.append(seg)
        idx += 1
    return re.compile("^" + "".join(re_parts) + "$")


def _glob_prefix_matches_locator_dir(locator_segments: list[str], glob_tokens: list[str]) -> bool:
    """Return True if a directory locator `a/b` could contain any path matched by `glob_tokens`."""
    li = 0
    gi = 0
    while li < len(locator_segments) and gi < len(glob_tokens):
        gtok = glob_tokens[gi]
        if gtok == "**":
            return True
        seg_re = "^" + "".join(
            "[^/]*" if ch == "*" else ("[^/]" if ch == "?" else re.escape(ch))
            for ch in gtok
        ) + "$"
        if re.match(seg_re, locator_segments[li]) is None:
            return False
        li += 1
        gi += 1
    return li == len(locator_segments)


def matches_any_exclusion(
    locator: str,
    globs: list[str],
    *,
    locator_type: str = "file",
) -> bool:
    """Return True if locator matches any exclusion glob OR (when locator_type=='directory') could contain any path matched by an exclusion glob."""
    raw_had_trailing_slash = locator.strip().replace("\\", "/").endswith("/")
    norm = normalize_rel_locator(locator)
    if raw_had_trailing_slash and locator_type == "file":
        raise ValueError(f"Directory-shaped locator with trailing slash cannot declare locator_type='file': {locator!r}")
    target = norm.split("://", 1)[1] if "://" in norm else norm
    target_segs = target.split("/")
    is_dir = locator_type == "directory" or raw_had_trailing_slash

    target_prefixes = [
        "/".join(target_segs[:k]) for k in range(1, len(target_segs) + 1)
    ]

    for g in globs:
        norm_g = validate_exclusion_glob(g)
        compiled = glob_to_regex(norm_g)
        # Match full target OR any ancestor directory prefix (so `secrets`, `**/secrets`, `*/secrets` all exclude descendants!)
        if any(compiled.match(prefix) is not None for prefix in target_prefixes):
            return True
        if is_dir:
            g_tokens = norm_g.split("/")
            if _glob_prefix_matches_locator_dir(target_segs, g_tokens):
                return True
    return False


def _is_pytest_command(command: Sequence[str] | None) -> bool:
    if not command:
        return False
    parts = [str(part) for part in command]
    for idx, part in enumerate(parts):
        if Path(part).name in ("pytest", "py.test"):
            return True
        if part in ("-mpytest", "-mpy.test"):
            return True
        if part == "-m" and idx + 1 < len(parts) and parts[idx + 1] in ("pytest", "py.test"):
            return True
        if idx > 0 and parts[idx - 1] in ("-c", "-lc") and ("pytest" in part or "py.test" in part):
            return True
    return False


def _is_unittest_command(command: Sequence[str] | None) -> bool:
    if not command:
        return False
    parts = [str(part) for part in command]
    for idx, part in enumerate(parts):
        if part == "-munittest":
            return True
        if part == "-m" and idx + 1 < len(parts) and parts[idx + 1] == "unittest":
            return True
    return False


def is_non_proving_before_exit_code(rc: int, command: Sequence[str] | None = None) -> bool:
    """Return True if exit code indicates timeout, signal death, or harness/usage error rather than a bug repro."""
    if rc in NON_PROVING_BEFORE_EXIT_CODES or rc < 0 or rc >= 128:
        return True
    if _is_pytest_command(command) and rc in _PYTEST_NON_PROVING_EXIT_CODES:
        return True
    if _is_unittest_command(command) and rc == 5:
        return True
    return False


_WIN_DRIVE_RE = re.compile(r"^[A-Za-z]:[\\/]")
_SHORT_FLAG_CLUSTER_RE = re.compile(r"^-[A-Za-z]+(.+)$")


def _extract_denylist_candidates(arg: str) -> tuple[list[str], bool]:
    seen: set[str] = set()
    worklist: list[str] = [arg]
    out: list[str] = []
    while worklist and len(out) < 64:
        cur = worklist.pop(0)
        if not cur or cur in seen:
            continue
        seen.add(cur)
        out.append(cur)
        short_m = _SHORT_FLAG_CLUSTER_RE.match(cur)
        if short_m and short_m.group(1) not in seen:
            worklist.append(short_m.group(1))
        if "@" in cur:
            for part in cur.split("@"):
                if part and part not in seen:
                    worklist.append(part)
        for sep in ("=", ","):
            if sep in cur:
                for part in cur.split(sep):
                    if part and part not in seen:
                        worklist.append(part)
        if ":" in cur:
            if _WIN_DRIVE_RE.match(cur):
                tail = cur[2:]
                if tail and tail not in seen:
                    worklist.append(tail)
            else:
                for part in cur.split(":"):
                    if part and part not in seen:
                        worklist.append(part)
    truncated = any(item and item not in seen for item in worklist)
    return out, truncated


def _collapse_dotdot(components: list[str]) -> list[str]:
    collapsed: list[str] = []
    for comp in components:
        if comp == "..":
            if collapsed and collapsed[-1] != "..":
                collapsed.pop()
            else:
                collapsed.append(comp)
        else:
            collapsed.append(comp)
    return collapsed


def evaluate_path_denylist(
    args: Sequence[str],
    *,
    sensitive_dirs: Collection[str],
    sensitive_runs: Sequence[Sequence[str]],
    component_patterns: Sequence[str],
) -> dict[str, Any]:
    """Evaluate path-bearing arguments component-by-component against caller-supplied denylist rules.

    Normalization preserves dotfiles (strips leading './' sequences, unifies '\\' to '/',
    collapses '..' segments, casefolds components, and extracts prefixed '@', '=', ':' forms)
    so nested, relative, absolute, traversal, and prefixed forms match identically.
    """
    dir_map = {d.casefold(): d for d in sensitive_dirs}
    run_tuples: list[tuple[tuple[str, ...], str]] = []
    for run in sensitive_runs:
        run_tuple = tuple(run)
        if not run_tuple or any(not isinstance(seg, str) or not seg for seg in run_tuple):
            raise ValueError(f"sensitive_runs entries must be non-empty sequences of non-empty strings: {run!r}")
        run_tuples.append((tuple(seg.casefold() for seg in run_tuple), "/".join(run_tuple)))
    pattern_tuple = tuple((p.casefold(), p) for p in component_patterns)

    for arg in args:
        if not isinstance(arg, str):
            raise TypeError(f"Denylist argument must be a string, got {type(arg).__name__}")
        if "\0" in arg:
            return {
                "ok": False,
                "matched_argument": arg,
                "matched_pattern": "<nul-byte>",
                "checked_count": len(args),
            }
        candidates, truncated = _extract_denylist_candidates(arg)
        if truncated:
            return {
                "ok": False,
                "matched_argument": arg,
                "matched_pattern": "<candidate-limit>",
                "checked_count": len(args),
            }
        for candidate in candidates:
            normalized = candidate
            while normalized.startswith("./"):
                normalized = normalized[2:]
            normalized = normalized.replace("\\", "/").rstrip("/")
            if normalized.startswith("/"):
                normalized = normalized.lstrip("/")
            raw_components = [c.casefold() for c in normalized.split("/") if c and c != "."]
            collapsed_components = _collapse_dotdot(raw_components)
            component_lists = (raw_components,) if collapsed_components == raw_components else (raw_components, collapsed_components)
            for components in component_lists:
                for index, component in enumerate(components):
                    matched = next(
                        (orig_pat for cf_pat, orig_pat in pattern_tuple if fnmatch.fnmatch(component, cf_pat)),
                        None,
                    )
                    if matched is None and component in dir_map:
                        matched = dir_map[component]
                    if matched is None:
                        for cf_run, orig_run in run_tuples:
                            if tuple(components[index : index + len(cf_run)]) == cf_run:
                                matched = orig_run
                                break
                    if matched is not None:
                        return {
                            "ok": False,
                            "matched_argument": arg,
                            "matched_pattern": matched,
                            "checked_count": len(args),
                        }
    return {
        "ok": True,
        "matched_argument": None,
        "matched_pattern": None,
        "checked_count": len(args),
    }


def canonical_item_digest(item: Any) -> str:
    encoded = json.dumps(item, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def compute_verification_snapshot(contract: dict[str, Any]) -> dict[str, Any]:
    """Derive an authoritative snapshot from a prior verification-contract.v1 object (including safe_recovery)."""
    return {
        "version": contract["version"],
        "target_surface_digest": canonical_item_digest(contract["target_surface"]),
        "covered_paths": list(contract["covered_paths"]),
        "precondition_digests": {
            p["id"]: canonical_item_digest(p) for p in contract["preconditions"]
        },
        "evidence_requirements_digest": canonical_item_digest(contract["evidence_requirements"]),
        "safe_recovery_digest": canonical_item_digest(contract["safe_recovery"]),
        "behavior_digests": {
            b["behavior_id"]: canonical_item_digest(b) for b in contract["expected_behaviors"]
        },
        "negative_test_digests": {
            n["negative_id"]: canonical_item_digest(n) for n in contract["negative_tests"]
        },
    }


def canonical_contract_digest(contract: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest of a verification contract excluding approval_id."""
    sanitized = copy.deepcopy(contract)
    mg = sanitized.get("mutation_governance")
    if isinstance(mg, dict):
        mg.pop("approval_id", None)
    return canonical_item_digest(sanitized)


def canonical_prose_rule_digest(rule: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest of a correction-rule.v1 document excluding prose approval_id."""
    sanitized = copy.deepcopy(rule)
    exc = sanitized.get("prose_only_judgment_exception")
    if isinstance(exc, dict):
        exc.pop("approval_id", None)
    return canonical_item_digest(sanitized)


SEMVER_TUPLE_RE = re.compile(
    r"^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:-([0-9A-Za-z.-]+))?(?:\+[0-9A-Za-z.-]+)?$"
)


def parse_semver_tuple(
    version_str: str,
) -> tuple[int, int, int, int, tuple[tuple[int, int, str], ...]]:
    """Parse SemVer 2.0.0 into a total-order comparison key preserving prerelease precedence."""
    m = SEMVER_TUPLE_RE.match(version_str)
    if m is None:
        raise ValueError(f"Invalid semver: {version_str!r}")
    major, minor, patch = int(m.group(1)), int(m.group(2)), int(m.group(3))
    prerelease = m.group(4)
    if prerelease is None:
        return (major, minor, patch, 1, ())
    pre_parts: list[tuple[int, int, str]] = []
    for part in prerelease.split("."):
        if not part:
            raise ValueError(f"Invalid semver prerelease identifier: {version_str!r}")
        if part.isdigit():
            if len(part) > 1 and part.startswith("0"):
                raise ValueError(f"Invalid semver numeric prerelease leading zero: {version_str!r}")
            pre_parts.append((0, int(part), ""))
        else:
            pre_parts.append((1, 0, part))
    return (major, minor, patch, 0, tuple(pre_parts))


def build_format_checker() -> FormatChecker:
    from jsonschema import FormatChecker

    checker = FormatChecker()

    @checker.checks("date-time", ValueError)
    def _check_rfc3339(instance: Any) -> bool:
        if not isinstance(instance, str):
            return True
        parse_rfc3339(instance)
        return True

    return checker


class SchemaRegistry:
    def __init__(self, schema_dir: Path = SCHEMA_DIR) -> None:
        from jsonschema import Draft202012Validator

        self.schema_dir = schema_dir
        self._format_checker = build_format_checker()
        self._validators: dict[str, Draft202012Validator] = {}
        for schema_uri, filename in SCHEMA_BY_ID.items():
            path = self.schema_dir / filename
            schema_obj = strict_json_loads(path.read_text(encoding="utf-8"))
            Draft202012Validator.check_schema(schema_obj)
            self._validators[schema_uri] = Draft202012Validator(
                schema_obj, format_checker=self._format_checker
            )

    def validate_schema(self, payload: dict[str, Any]) -> list[dict[str, str]]:
        non_finite = find_non_finite_numbers(payload)
        if non_finite:
            return [
                {
                    "code": "NON_FINITE_NUMBER",
                    "path": p,
                    "message": f"Non-finite float (NaN/Infinity) prohibited at {p}",
                }
                for p in non_finite
            ]
        schema_uri = payload.get("schema")
        if not isinstance(schema_uri, str) or schema_uri not in self._validators:
            return [
                {
                    "code": "UNKNOWN_SCHEMA",
                    "message": f"Unsupported or missing schema URI: {schema_uri!r}",
                }
            ]
        validator = self._validators[schema_uri]
        errors: list[dict[str, str]] = []
        for err in sorted(validator.iter_errors(payload), key=lambda e: list(e.absolute_path)):
            loc = ".".join(str(p) for p in err.absolute_path) or "<root>"
            errors.append({"code": "SCHEMA_VIOLATION", "path": loc, "message": err.message})
        return errors


def _tenant_allowed_for_policy(actor_tenant: str, policy: dict[str, Any], *, shared_resource: bool) -> bool:
    if actor_tenant == policy["tenant_id"]:
        return True
    trusted = set(policy.get("federated_trusted_tenants") or [])
    return (
        policy["governance_model"] == "federated"
        and actor_tenant in trusted
        and shared_resource
    )


def _role_is_attenuated(
    candidate_role: dict[str, Any],
    authority_role: dict[str, Any],
    *,
    authority_tainted: bool,
) -> bool:
    """Return True iff candidate_role is no broader than authority_role across all dimensions."""
    if not set(candidate_role["allowed_actions"]).issubset(set(authority_role["allowed_actions"])):
        return False
    if not set(candidate_role["allowed_environments"]).issubset(set(authority_role["allowed_environments"])):
        return False
    if candidate_role["max_budget_usd"] > authority_role["max_budget_usd"] + 1e-9:
        return False
    if candidate_role["can_approve"] and not authority_role["can_approve"]:
        return False
    if candidate_role.get("can_authorize_contract_weakening", False) and not authority_role.get("can_authorize_contract_weakening", False):
        return False
    if authority_tainted and not candidate_role["untrusted_input_exposed"]:
        return False
    return True


def evaluate_policy_request(
    policy: dict[str, Any],
    *,
    trusted_clock: datetime,
    mutate_state_on_allow: bool = False,
) -> dict[str, Any]:
    """Deterministically evaluate policy.v1 evaluation_request -> ALLOW | DENY | REQUIRE_APPROVAL | REQUIRE_EVIDENCE.

    Every security-critical input (clock, principal identity/roles, resource tenant/environment/visibility,
    action risk/reversibility/consequentiality, cumulative + reserved mission spend, verified evidence, and
    issued approval grants) is resolved exclusively from the authoritative control-plane registries in `policy`.
    When `mutate_state_on_allow=True`, accepted single-use approvals are marked `consumed=True` and
    `estimated_cost_usd` is reserved in-memory in `mission_ledgers[mission_id]["reserved_usd"]`
    (production multi-process deployments back these mutations with transactional compare-and-swap storage).
    """
    if not isinstance(trusted_clock, datetime) or trusted_clock.tzinfo is None:
        raise ValueError("trusted_clock (timezone-aware UTC datetime) is mandatory for policy evaluation")

    if find_non_finite_numbers(policy):
        return {
            "verdict": "DENY",
            "reason_code": "NON_FINITE_NUMBER",
            "detail": "Policy or request contains NaN/Infinity numeric values.",
        }

    req = policy["evaluation_request"]
    now = trusted_clock
    principal = req["principal"]
    proposed = req["proposed_action"]
    scope = req["scope"]
    risk = req["risk"]
    budget = req["budget"]
    action = proposed["action"]

    principals_reg = policy["principals"]
    roles = policy["roles"]
    action_cat = policy["action_catalog"]
    resources_reg = policy["resources"]
    ledgers_reg = policy["mission_ledgers"]
    evidence_store = policy["evidence_store"]
    approval_store = policy["approval_store"]

    # 0a. Reject clock skew (>300s)
    req_time = parse_rfc3339(req["evaluated_at"])
    if abs((now - req_time).total_seconds()) > 300:
        return {
            "verdict": "DENY",
            "reason_code": "REQUEST_CLOCK_SKEW_REJECTED",
            "detail": "Request evaluated_at diverges from authoritative trusted_clock by > 300s.",
        }

    # 0b. Authoritative principal lookup
    p_rec = principals_reg.get(principal["principal_id"])
    if p_rec is None:
        return {
            "verdict": "DENY",
            "reason_code": "UNREGISTERED_PRINCIPAL",
            "detail": f"Principal {principal['principal_id']!r} is not registered in policy principals.",
        }
    if (
        p_rec["tenant_id"] != principal["tenant_id"]
        or p_rec["actor_kind"] != principal["actor_kind"]
        or p_rec.get("model_family") != principal.get("model_family")
    ):
        return {
            "verdict": "DENY",
            "reason_code": "PRINCIPAL_BINDING_SPOOF_DETECTED",
            "detail": "Request principal attributes do not match authoritative principal registry.",
        }

    # 0c. Authoritative resource registry lookup & cross-tenant isolation (Invariant 5)
    res_rec = resources_reg.get(scope["resource_id"])
    if res_rec is None:
        return {
            "verdict": "DENY",
            "reason_code": "UNREGISTERED_RESOURCE",
            "detail": f"Resource {scope['resource_id']!r} is not registered in policy resources.",
        }
    if res_rec["tenant_id"] != policy["tenant_id"]:
        return {
            "verdict": "DENY",
            "reason_code": "CROSS_TENANT_RESOURCE_MISMATCH",
            "detail": "Resource tenant does not match governing policy tenant.",
        }
    if (
        scope["resource_tenant_id"] != res_rec["tenant_id"]
        or scope["environment"] != res_rec["environment"]
        or scope["visibility"] != res_rec["visibility"]
    ):
        if scope["resource_tenant_id"] != policy["tenant_id"]:
            return {
                "verdict": "DENY",
                "reason_code": "CROSS_TENANT_RESOURCE_MISMATCH",
                "detail": "Requested resource_tenant_id does not match governing policy tenant.",
            }
        return {
            "verdict": "DENY",
            "reason_code": "RESOURCE_SCOPE_SPOOF_DETECTED",
            "detail": "Request scope attributes do not match authoritative resource registry.",
        }

    is_shared = res_rec["visibility"] == "federated_shared"
    if not _tenant_allowed_for_policy(p_rec["tenant_id"], policy, shared_resource=is_shared):
        return {
            "verdict": "DENY",
            "reason_code": "CROSS_TENANT_ACCESS_DENIED",
            "detail": "Principal cannot access another tenant's private resource.",
        }

    # 0d. Authoritative action classification & minimum cost floor lookup
    act_rec = action_cat.get(action)
    if act_rec is None:
        return {
            "verdict": "DENY",
            "reason_code": "UNCLASSIFIED_ACTION",
            "detail": f"Action {action!r} is missing from authoritative action_catalog.",
        }
    if risk["level"] != act_rec["risk_level"] or risk["reversibility"] != act_rec["reversibility"]:
        return {
            "verdict": "DENY",
            "reason_code": "RISK_CLASSIFICATION_SPOOF_DETECTED",
            "detail": (
                f"Request risk ({risk['level']}/{risk['reversibility']}) contradicts authoritative "
                f"action_catalog ({act_rec['risk_level']}/{act_rec['reversibility']})."
            ),
        }
    if budget["estimated_cost_usd"] + 1e-9 < act_rec["min_cost_usd"]:
        return {
            "verdict": "DENY",
            "reason_code": "ACTION_COST_UNDERSTATED_SPOOF_DETECTED",
            "detail": (
                f"Request estimated_cost_usd ({budget['estimated_cost_usd']}) is below authoritative "
                f"action_catalog min_cost_usd ({act_rec['min_cost_usd']})."
            ),
        }

    # 0e. Authoritative mission spend, tenant, principal, and resource binding lookup
    ledger_rec = ledgers_reg.get(budget["mission_id"])
    if ledger_rec is None:
        return {
            "verdict": "DENY",
            "reason_code": "UNKNOWN_MISSION_LEDGER",
            "detail": f"Mission {budget['mission_id']!r} not found in authoritative mission_ledgers.",
        }
    if (
        ledger_rec["tenant_id"] != policy["tenant_id"]
        or principal["principal_id"] not in ledger_rec["authorized_principals"]
        or scope["resource_id"] not in ledger_rec["authorized_resources"]
    ):
        return {
            "verdict": "DENY",
            "reason_code": "MISSION_LEDGER_UNAUTHORIZED_BINDING",
            "detail": "Mission ledger is not authorized for this tenant, principal, or target resource.",
        }
    if ledger_rec.get("overrun_locked", False):
        return {
            "verdict": "DENY",
            "reason_code": "MISSION_BUDGET_OVERRUN_LOCKED",
            "detail": f"Mission {budget['mission_id']!r} is locked due to a prior settlement cost-cap overrun.",
        }
    if (
        abs(budget["mission_spent_usd"] - ledger_rec["spent_usd"]) > 1e-6
        or abs(budget["mission_limit_usd"] - ledger_rec["limit_usd"]) > 1e-6
    ):
        return {
            "verdict": "DENY",
            "reason_code": "MISSION_LEDGER_SPOOF_DETECTED",
            "detail": "Request spend or limit contradicts authoritative mission_ledgers.",
        }

    # Fail closed if any assigned role on acting principal is undefined in policy.roles
    if any(r not in roles for r in p_rec["assigned_roles"]):
        return {
            "verdict": "DENY",
            "reason_code": "UNDEFINED_PRINCIPAL_ROLE",
            "detail": "Principal carries an undefined role in assigned_roles.",
        }

    # Carry untrusted_input_exposed taint across ALL roles assigned to the principal
    principal_tainted = any(
        roles[r]["untrusted_input_exposed"]
        for r in p_rec["assigned_roles"]
    )

    # 2. Zero self-authority escalation, non-redelegatability, & role-grant attenuation across ALL actor kinds (Invariant 6)
    target_role_grant = proposed.get("target_role_grant")
    grantee_id = proposed.get("grantee_principal_id")
    delegation_id = principal.get("delegation_id")
    is_authority_mutation = (
        target_role_grant is not None
        or grantee_id is not None
        or act_rec["consequential_category"] == "authority_mutation"
        or action.startswith("authority.")
        or action.startswith("policy.grant")
    )
    if delegation_id and is_authority_mutation:
        return {
            "verdict": "DENY",
            "reason_code": "DELEGATED_AUTHORITY_REDELEGATION_DENIED",
            "detail": "Delegated principals cannot grant roles or redelegate authority (non_redelegatable=true).",
        }
    if is_authority_mutation:
        if p_rec["actor_kind"] == "agent":
            return {
                "verdict": "DENY",
                "reason_code": "SELF_AUTHORITY_ESCALATION_DENIED",
                "detail": "Agent actors may never grant roles or mutate policy authority.",
            }
        if not grantee_id or grantee_id == principal["principal_id"] or not target_role_grant:
            return {
                "verdict": "DENY",
                "reason_code": "SELF_AUTHORITY_ESCALATION_DENIED",
                "detail": "Authority grant requires a distinct grantee_principal_id and explicit target_role_grant.",
            }
        if grantee_id not in principals_reg or target_role_grant not in roles:
            return {
                "verdict": "DENY",
                "reason_code": "INVALID_ROLE_GRANT_TARGET",
                "detail": "grantee_principal_id or target_role_grant is unregistered.",
            }
        grantee_rec = principals_reg[grantee_id]
        target_role_def = roles[target_role_grant]
        if (
            not _tenant_allowed_for_policy(grantee_rec["tenant_id"], policy, shared_resource=is_shared)
            or grantee_rec["actor_kind"] not in target_role_def["actor_kinds"]
        ):
            return {
                "verdict": "DENY",
                "reason_code": "INVALID_ROLE_GRANT_TARGET",
                "detail": "Grantee tenant or actor_kind is incompatible with target_role_grant.",
            }

    # 3. Role & Delegation resolution (Invariant 2 & Invariant 6)
    effective_role_name = principal["role"]
    dlg: dict[str, Any] | None = None
    if delegation_id:
        delegations = {d["delegation_id"]: d for d in (policy.get("delegations") or [])}
        dlg = delegations.get(delegation_id)
        if dlg is None:
            return {
                "verdict": "DENY",
                "reason_code": "UNKNOWN_DELEGATION",
                "detail": f"Delegation {delegation_id} not found.",
            }
        if not dlg.get("non_redelegatable", False):
            return {
                "verdict": "DENY",
                "reason_code": "DELEGATED_AUTHORITY_REDELEGATION_DENIED",
                "detail": "All SOC delegations must enforce non_redelegatable=true.",
            }
        if dlg["grantee_principal_id"] != principal["principal_id"]:
            return {
                "verdict": "DENY",
                "reason_code": "DELEGATION_PRINCIPAL_MISMATCH",
                "detail": "Delegation grantee does not match acting principal.",
            }
        if dlg["grantor_principal_id"] == dlg["grantee_principal_id"]:
            return {
                "verdict": "DENY",
                "reason_code": "SELF_DELEGATION_DENIED",
                "detail": "Principal cannot delegate authority to itself.",
            }
        grantor_rec = principals_reg.get(dlg["grantor_principal_id"])
        grantor_role_def = roles.get(dlg["grantor_role"])
        delegated_role_def = roles.get(dlg["delegated_role"])
        if (
            grantor_rec is None
            or grantor_role_def is None
            or delegated_role_def is None
            or dlg["grantor_role"] not in grantor_rec["assigned_roles"]
        ):
            return {
                "verdict": "DENY",
                "reason_code": "INVALID_DELEGATION_GRANTOR_AUTHORITY",
                "detail": "Delegation grantor or role is undefined or unassigned.",
            }
        # Agents may NEVER act as delegation grantors!
        if grantor_rec["actor_kind"] == "agent":
            return {
                "verdict": "DENY",
                "reason_code": "AGENT_DELEGATION_GRANTOR_DENIED",
                "detail": "Agent actors may never delegate authority to other principals.",
            }
        if not _tenant_allowed_for_policy(grantor_rec["tenant_id"], policy, shared_resource=is_shared):
            return {
                "verdict": "DENY",
                "reason_code": "FOREIGN_TENANT_DELEGATION_DENIED",
                "detail": "Delegation grantor belongs to an untrusted foreign tenant.",
            }
        if any(r not in roles for r in grantor_rec["assigned_roles"]):
            return {
                "verdict": "DENY",
                "reason_code": "UNDEFINED_PRINCIPAL_ROLE",
                "detail": "Delegation grantor carries an undefined role in assigned_roles.",
            }
        # Compute taint across ALL assigned roles of the grantor so taint can never be laundered
        grantor_tainted = any(
            roles[r]["untrusted_input_exposed"]
            for r in grantor_rec["assigned_roles"]
        )
        principal_tainted = principal_tainted or grantor_tainted

        if (
            not set(dlg["scoped_actions"]).issubset(set(grantor_role_def["allowed_actions"]))
            or not _role_is_attenuated(delegated_role_def, grantor_role_def, authority_tainted=grantor_tainted)
        ):
            return {
                "verdict": "DENY",
                "reason_code": "DELEGATION_PRIVILEGE_ESCALATION_DENIED",
                "detail": "Delegated role exceeds grantor authority in actions, environments, budget, approval/weakening rights, or taint.",
            }
        if parse_rfc3339(dlg["expires_at"]) <= now or parse_rfc3339(dlg["issued_at"]) > now:
            return {
                "verdict": "DENY",
                "reason_code": "EXPIRED_DELEGATION",
                "detail": "Delegation grant has expired or is not yet valid.",
            }
        if (
            action not in dlg["scoped_actions"]
            or scope["resource_id"] not in dlg["scoped_resources"]
            or dlg["parameters_digest"] != proposed["parameters_digest"]
            or dlg["artifact_revision"] != proposed["artifact_revision"]
        ):
            return {
                "verdict": "DENY",
                "reason_code": "DELEGATION_SCOPE_EXCEEDED",
                "detail": "Action, resource, parameters_digest, or artifact_revision outside delegated scope.",
            }
        effective_role_name = dlg["delegated_role"]
    else:
        if effective_role_name not in p_rec["assigned_roles"]:
            return {
                "verdict": "DENY",
                "reason_code": "UNASSIGNED_PRINCIPAL_ROLE",
                "detail": f"Principal {principal['principal_id']} is not assigned role {effective_role_name!r}.",
            }

    role_def = roles.get(effective_role_name)
    if role_def is None:
        return {
            "verdict": "DENY",
            "reason_code": "UNKNOWN_ROLE",
            "detail": f"Role {effective_role_name!r} is not defined in policy.",
        }
    if p_rec["actor_kind"] not in role_def["actor_kinds"]:
        return {
            "verdict": "DENY",
            "reason_code": "ACTOR_KIND_NOT_PERMITTED_FOR_ROLE",
            "detail": f"Actor kind {p_rec['actor_kind']} cannot assume role {effective_role_name}.",
        }
    if action not in role_def["allowed_actions"]:
        return {
            "verdict": "DENY",
            "reason_code": "ACTION_NOT_PERMITTED_FOR_ROLE",
            "detail": f"Action {action} not allowed for role {effective_role_name}.",
        }
    if res_rec["environment"] not in role_def["allowed_environments"]:
        return {
            "verdict": "DENY",
            "reason_code": "ENVIRONMENT_NOT_PERMITTED_FOR_ROLE",
            "detail": f"Environment {res_rec['environment']} not allowed for role {effective_role_name}.",
        }

    # If granting a role to another principal, target_role_grant must also be attenuated by caller's effective role
    if is_authority_mutation and target_role_grant:
        if not _role_is_attenuated(roles[target_role_grant], role_def, authority_tainted=principal_tainted):
            return {
                "verdict": "DENY",
                "reason_code": "ROLE_GRANT_EXCEEDS_CALLER_AUTHORITY",
                "detail": "Cannot grant a target_role_grant broader than caller's effective role.",
            }

    # 4. Budget ceiling check including in-flight `reserved_usd` (Invariant 7)
    projected_spend = ledger_rec["spent_usd"] + ledger_rec["reserved_usd"] + budget["estimated_cost_usd"]
    effective_ceiling = min(ledger_rec["limit_usd"], role_def["max_budget_usd"])
    if not math.isfinite(projected_spend) or not math.isfinite(effective_ceiling) or projected_spend > effective_ceiling + 1e-9:
        return {
            "verdict": "DENY",
            "reason_code": "BUDGET_LIMIT_EXCEEDED",
            "detail": f"Projected spend (spent+reserved+est={projected_spend:.4f}) exceeds ceiling {effective_ceiling:.4f}.",
        }

    # 5. Match applicable rules
    matching_rules = []
    for rule in policy["rules"]:
        action_match = "*" in rule["actions"] or action in rule["actions"]
        env_match = res_rec["environment"] in rule["environments"]
        risk_match = act_rec["risk_level"] in rule["risk_levels"]
        rev_match = act_rec["reversibility"] in rule["reversibility"]
        if action_match and env_match and risk_match and rev_match:
            matching_rules.append(rule)

    if not matching_rules:
        return {
            "verdict": "DENY",
            "reason_code": "DEFAULT_FAIL_CLOSED_NO_RULE",
            "detail": "No policy rule matched; fail-closed default is DENY.",
        }

    for rule in matching_rules:
        if rule["effect"] == "DENY":
            return {
                "verdict": "DENY",
                "reason_code": "EXPLICIT_RULE_DENY",
                "rule_id": rule["rule_id"],
                "detail": f"Denied by explicit rule {rule['rule_id']}.",
            }
        max_act = rule.get("max_action_cost_usd")
        if max_act is not None and budget["estimated_cost_usd"] > max_act + 1e-9:
            return {
                "verdict": "DENY",
                "reason_code": "ACTION_COST_CAP_EXCEEDED",
                "rule_id": rule["rule_id"],
                "detail": f"Estimated action cost exceeds rule cap {max_act}.",
            }

    # Untrusted-input money/consequential airgap: triggers on ANY spend (>0 USD), ANY consequential_category != "none",
    # ANY production environment mutation, OR high/critical/irreversible risk — zero risk-label exemption!
    effective_tainted = principal_tainted or role_def["untrusted_input_exposed"]
    untrusted_consequential = effective_tainted and (
        budget["estimated_cost_usd"] > 0.0
        or act_rec["consequential_category"] != "none"
        or res_rec["environment"] == "production"
        or act_rec["risk_level"] in {"high", "critical"}
        or act_rec["reversibility"] == "irreversible"
    )

    # Resolve verified evidence exclusively from authoritative evidence_store (bound to exact artifact_revision, trusted tenant, and independent issuer!)
    supplied_evidence_kinds: set[str] = set()
    for evid in req["evidence_ids"]:
        ev_rec = evidence_store.get(evid)
        if ev_rec is None or ev_rec["evidence_id"] != evid:
            return {
                "verdict": "DENY",
                "reason_code": "UNKNOWN_OR_FORGED_EVIDENCE_ID",
                "detail": f"Evidence ID {evid!r} not found in authoritative evidence_store.",
            }
        issuer_rec = principals_reg.get(ev_rec["issuer_principal_id"])
        if issuer_rec is None:
            return {
                "verdict": "DENY",
                "reason_code": "UNREGISTERED_EVIDENCE_ISSUER",
                "detail": f"Evidence {evid!r} issuer is not a registered principal.",
            }
        if not _tenant_allowed_for_policy(issuer_rec["tenant_id"], policy, shared_resource=is_shared):
            return {
                "verdict": "DENY",
                "reason_code": "FOREIGN_TENANT_EVIDENCE_ISSUER_DENIED",
                "detail": f"Evidence {evid!r} issuer belongs to an untrusted foreign tenant.",
            }
        if ev_rec["issuer_principal_id"] == principal["principal_id"]:
            return {
                "verdict": "DENY",
                "reason_code": "SELF_ISSUED_EVIDENCE_PROHIBITED",
                "detail": f"Acting principal cannot self-issue required verification evidence {evid!r}.",
            }
        if ev_rec["artifact_revision"] != proposed["artifact_revision"]:
            return {
                "verdict": "DENY",
                "reason_code": "STALE_EVIDENCE_ARTIFACT_REVISION",
                "detail": f"Evidence {evid!r} revision {ev_rec['artifact_revision']} != proposed revision {proposed['artifact_revision']}.",
            }
        supplied_evidence_kinds.add(ev_rec["kind"])
    for rule in matching_rules:
        req_ev = set(rule.get("required_evidence_kinds") or [])
        missing_ev = sorted(req_ev - supplied_evidence_kinds)
        if missing_ev:
            return {
                "verdict": "REQUIRE_EVIDENCE",
                "reason_code": "MISSING_REQUIRED_EVIDENCE",
                "missing_evidence_kinds": missing_ev,
                "detail": f"Missing required evidence kinds: {missing_ev}",
            }
        if rule["effect"] == "REQUIRE_EVIDENCE" and not req_ev and not supplied_evidence_kinds:
            return {
                "verdict": "REQUIRE_EVIDENCE",
                "reason_code": "EVIDENCE_REQUIRED",
                "detail": f"Rule {rule['rule_id']} requires supporting evidence.",
            }

    approval_rules = [r for r in matching_rules if r["effect"] == "REQUIRE_APPROVAL"]
    # Even if the matched rule says ALLOW, untrusted_consequential forces human approval lookup!
    if untrusted_consequential and not approval_rules:
        synthetic_req = {
            "quorum": 1,
            "approver_roles": [rname for rname, rdef in roles.items() if rdef["can_approve"]],
            "require_distinct_principal": True,
            "require_distinct_model_family": False,
            "bind_artifact_revision": True,
        }
        approval_rules = [{"rule_id": "rul_implicit_airgap", "approval_requirement": synthetic_req}]

    used_approval_ids: set[str] = set()
    for rule in approval_rules:
        req_spec = rule["approval_requirement"]
        must_distinct_principal = req_spec["require_distinct_principal"] or untrusted_consequential
        valid_approvers: set[str] = set()
        has_verified_human_approver = False
        rejection_reasons: list[str] = []

        for aid in req["approval_ids"]:
            grant = approval_store.get(aid)
            if grant is None:
                rejection_reasons.append("UNKNOWN_OR_FORGED_APPROVAL_ID")
                continue
            if grant["approval_id"] != aid or grant["target_kind"] != "policy_action":
                rejection_reasons.append("INVALID_APPROVAL_TARGET_KIND")
                continue
            if grant["consumed"]:
                rejection_reasons.append("APPROVAL_ALREADY_CONSUMED")
                continue
            app_rec = principals_reg.get(grant["approver_principal_id"])
            if app_rec is None or grant["approver_role"] not in app_rec["assigned_roles"]:
                rejection_reasons.append("UNREGISTERED_APPROVER_PRINCIPAL")
                continue
            if not _tenant_allowed_for_policy(app_rec["tenant_id"], policy, shared_resource=is_shared):
                rejection_reasons.append("FOREIGN_TENANT_APPROVER_DENIED")
                continue
            approver_role_def = roles.get(grant["approver_role"])
            if approver_role_def is None or not approver_role_def["can_approve"]:
                rejection_reasons.append("APPROVER_ROLE_LACKS_AUTHORITY")
                continue
            if app_rec["actor_kind"] not in approver_role_def["actor_kinds"]:
                rejection_reasons.append("APPROVER_ACTOR_KIND_INVALID")
                continue
            if grant["approver_role"] not in req_spec["approver_roles"]:
                rejection_reasons.append("APPROVER_ROLE_NOT_ELIGIBLE")
                continue
            if untrusted_consequential and app_rec["actor_kind"] != "human":
                rejection_reasons.append("HUMAN_APPROVER_REQUIRED_FOR_AIRGAP")
                continue
            if must_distinct_principal and grant["approver_principal_id"] == principal["principal_id"]:
                rejection_reasons.append("SELF_APPROVAL_PROHIBITED")
                continue
            if grantee_id and grant["approver_principal_id"] == grantee_id:
                rejection_reasons.append("BENEFICIARY_SELF_APPROVAL_PROHIBITED")
                continue
            if must_distinct_principal and delegation_id and dlg is not None and grant["approver_principal_id"] == dlg["grantor_principal_id"]:
                rejection_reasons.append("DELEGATION_GRANTOR_APPROVAL_PROHIBITED")
                continue
            if req_spec["require_distinct_model_family"]:
                p_fam = p_rec.get("model_family")
                a_fam = app_rec.get("model_family")
                if (p_rec["actor_kind"] != "human" and not p_fam) or (app_rec["actor_kind"] != "human" and not a_fam):
                    rejection_reasons.append("MISSING_NONHUMAN_MODEL_FAMILY")
                    continue
                if p_fam and a_fam and p_fam == a_fam:
                    rejection_reasons.append("SAME_MODEL_FAMILY_APPROVAL_PROHIBITED")
                    continue
            # Exact binding over mission, requester principal, action, resource, grantee, target_role_grant, max_approved_cost_usd, parameters_digest, and artifact_revision!
            if grant["scoped_requester_principal_id"] != principal["principal_id"]:
                rejection_reasons.append("APPROVAL_REQUESTER_PRINCIPAL_MISMATCH")
                continue
            if (
                grant["scoped_mission_id"] != budget["mission_id"]
                or grant["scoped_action"] != action
                or grant["scoped_resource"] != scope["resource_id"]
            ):
                rejection_reasons.append("APPROVAL_SCOPE_MISMATCH")
                continue
            if (
                grant.get("scoped_grantee_principal_id") != proposed.get("grantee_principal_id")
                or grant.get("scoped_target_role_grant") != proposed.get("target_role_grant")
            ):
                rejection_reasons.append("APPROVAL_ROLE_GRANT_TARGET_MISMATCH")
                continue
            if budget["estimated_cost_usd"] > grant["max_approved_cost_usd"] + 1e-9:
                rejection_reasons.append("APPROVAL_COST_BOUND_EXCEEDED")
                continue
            if grant["parameters_digest"] != proposed["parameters_digest"]:
                rejection_reasons.append("APPROVAL_PARAMETERS_DIGEST_MISMATCH")
                continue
            if grant["artifact_revision"] != proposed["artifact_revision"]:
                rejection_reasons.append("STALE_ARTIFACT_REVISION_APPROVAL")
                continue
            if parse_rfc3339(grant["expires_at"]) <= now or parse_rfc3339(grant["issued_at"]) > now:
                rejection_reasons.append("EXPIRED_AUTHORIZATION")
                continue

            valid_approvers.add(grant["approver_principal_id"])
            used_approval_ids.add(aid)
            if app_rec["actor_kind"] == "human":
                has_verified_human_approver = True

        if untrusted_consequential and not has_verified_human_approver:
            primary_reason = (
                rejection_reasons[0]
                if rejection_reasons
                else "HUMAN_APPROVER_REQUIRED_FOR_AIRGAP"
            )
            return {
                "verdict": "REQUIRE_APPROVAL",
                "reason_code": primary_reason,
                "valid_approvals": len(valid_approvers),
                "required_quorum": req_spec["quorum"],
                "rejection_reasons": rejection_reasons,
                "detail": "Untrusted-input consequential airgap requires at least one verified human approver from approval_store.",
            }

        if len(valid_approvers) < req_spec["quorum"]:
            primary_reason = rejection_reasons[0] if rejection_reasons else "INSUFFICIENT_APPROVAL_QUORUM"
            return {
                "verdict": "REQUIRE_APPROVAL",
                "reason_code": primary_reason,
                "valid_approvals": len(valid_approvers),
                "required_quorum": req_spec["quorum"],
                "rejection_reasons": rejection_reasons,
                "detail": f"Approval quorum not met ({len(valid_approvers)}/{req_spec['quorum']}).",
            }

    cap_candidates: list[float] = [
        max(0.0, role_def["max_budget_usd"] - ledger_rec["spent_usd"]),
        max(0.0, ledger_rec["limit_usd"] - ledger_rec["spent_usd"]),
    ]
    for r in matching_rules:
        if r.get("max_action_cost_usd") is not None:
            cap_candidates.append(float(r["max_action_cost_usd"]))
    for aid in used_approval_ids:
        cap_candidates.append(float(approval_store[aid]["max_approved_cost_usd"]))
    approved_cost_cap_usd = min(cap_candidates)

    if mutate_state_on_allow:
        for aid in used_approval_ids:
            approval_store[aid]["consumed"] = True
        ledger_rec["reserved_usd"] += budget["estimated_cost_usd"]
        active_res = ledger_rec.setdefault("active_reservations", {})
        rsv_seq = len(active_res) + 1
        rsv_digest = hashlib.sha256(
            f"{budget['mission_id']}:{req['request_id']}:{rsv_seq}".encode("utf-8")
        ).hexdigest()[:32]
        reservation_id = f"rsv_{rsv_digest}"
        active_res[reservation_id] = {
            "reservation_id": reservation_id,
            "mission_id": budget["mission_id"],
            "principal_id": principal["principal_id"],
            "reserved_cost_usd": budget["estimated_cost_usd"],
            "approved_cost_cap_usd": approved_cost_cap_usd,
            "status": "open",
        }
        return {
            "verdict": "ALLOW",
            "reason_code": "POLICY_AUTHORIZED",
            "committed": True,
            "reservation_id": reservation_id,
            "consumed_approval_ids": sorted(used_approval_ids),
            "reserved_cost_usd": budget["estimated_cost_usd"],
            "approved_cost_cap_usd": approved_cost_cap_usd,
            "detail": "All policy, tenant, budget, evidence, and approval-store invariants satisfied; single-use approvals consumed and budget reserved.",
        }

    return {
        "verdict": "ALLOW",
        "reason_code": "POLICY_AUTHORIZED",
        "committed": False,
        "would_consume_approval_ids": sorted(used_approval_ids),
        "would_reserve_cost_usd": budget["estimated_cost_usd"],
        "approved_cost_cap_usd": approved_cost_cap_usd,
        "detail": "Dry-run policy evaluation satisfied (state unmutated; call with mutate_state_on_allow=True or evaluate_separated_policy_request to commit).",
    }


TRUSTED_REGISTRY_KEYS = frozenset({
    "roles",
    "principals",
    "action_catalog",
    "resources",
    "mission_ledgers",
    "evidence_store",
    "approval_store",
    "delegations",
    "rules",
    "policy_id",
    "tenant_id",
    "governance_model",
    "federated_trusted_tenants",
})

_DEFAULT_SCHEMA_REGISTRY: SchemaRegistry | None = None


def _get_default_schema_registry() -> SchemaRegistry:
    global _DEFAULT_SCHEMA_REGISTRY
    if _DEFAULT_SCHEMA_REGISTRY is None:
        _DEFAULT_SCHEMA_REGISTRY = SchemaRegistry()
    return _DEFAULT_SCHEMA_REGISTRY


def evaluate_separated_policy_request(
    trusted_registries: dict[str, Any],
    untrusted_request: dict[str, Any],
    *,
    trusted_clock: datetime,
    mutate_state_on_allow: bool = True,
) -> dict[str, Any]:
    """Production trust-boundary API separating authoritative control-plane registries from an untrusted caller request."""
    if not isinstance(trusted_registries, dict) or not isinstance(untrusted_request, dict):
        return {
            "verdict": "DENY",
            "reason_code": "MALFORMED_POLICY_OR_REQUEST_SCHEMA",
            "detail": "Both trusted_registries and untrusted_request must be JSON objects.",
        }
    smuggled = sorted(set(untrusted_request.keys()) & TRUSTED_REGISTRY_KEYS)
    if smuggled:
        return {
            "verdict": "DENY",
            "reason_code": "UNTRUSTED_REQUEST_CONTAINS_REGISTRY_KEYS",
            "detail": f"Untrusted request attempted to supply authoritative registry keys: {smuggled}",
        }
    envelope = dict(trusted_registries)
    envelope["evaluation_request"] = copy.deepcopy(untrusted_request)
    schema_errs = _get_default_schema_registry().validate_schema(envelope)
    if schema_errs:
        return {
            "verdict": "DENY",
            "reason_code": "MALFORMED_POLICY_OR_REQUEST_SCHEMA",
            "errors": schema_errs,
            "detail": f"Schema validation failed on policy/request envelope: {schema_errs[0]['message']}",
        }
    return evaluate_policy_request(
        envelope,
        trusted_clock=trusted_clock,
        mutate_state_on_allow=mutate_state_on_allow,
    )


def settle_mission_reservation(
    trusted_registries: dict[str, Any],
    reservation_id: str,
    *,
    actual_spent_usd: float | None = None,
) -> dict[str, Any]:
    """Settle (`actual_spent_usd` >= 0) or roll back (`actual_spent_usd is None`) an open reservation by its unique `reservation_id`.

    Always records real `actual_spent_usd` onto `spent_usd` before checking caps; if actual spend exceeds
    the reservation amount, the approved/rule/role cost cap, or the mission limit, the ledger records the real
    overspend, sets `overrun_locked=True` to block all subsequent spend on the mission, and returns `ok=False`
    with `SETTLEMENT_COST_CAP_OVERRUN`.
    """
    target_ledger: dict[str, Any] | None = None
    target_rsv: dict[str, Any] | None = None
    for ledger in trusted_registries.get("mission_ledgers", {}).values():
        active_map = ledger.get("active_reservations", {})
        if reservation_id in active_map:
            target_ledger = ledger
            target_rsv = active_map[reservation_id]
            break
    if target_ledger is None or target_rsv is None:
        raise KeyError(f"UNKNOWN_RESERVATION_ID: {reservation_id!r}")
    if target_rsv["status"] != "open":
        raise ValueError(f"RESERVATION_ALREADY_SETTLED: {reservation_id!r} has status={target_rsv['status']!r}")

    # Validate actual_spent_usd BEFORE mutating reserved_usd or status so invalid inputs are 100% atomic no-ops!
    if actual_spent_usd is not None:
        if (
            isinstance(actual_spent_usd, bool)
            or not isinstance(actual_spent_usd, (int, float))
            or not math.isfinite(actual_spent_usd)
            or actual_spent_usd < 0.0
        ):
            raise ValueError("actual_spent_usd must be a finite non-negative number")

    rsv_amt = float(target_rsv["reserved_cost_usd"])
    target_ledger["reserved_usd"] = max(0.0, float(target_ledger["reserved_usd"]) - rsv_amt)

    if actual_spent_usd is None:
        target_rsv["status"] = "rolled_back"
        return {
            "ok": True,
            "reason_code": "RESERVATION_ROLLED_BACK",
            "reservation_id": reservation_id,
            "overrun_locked": bool(target_ledger.get("overrun_locked", False)),
            "spent_usd": target_ledger["spent_usd"],
            "reserved_usd": target_ledger["reserved_usd"],
        }

    # ALWAYS record real spend so the ledger never understates expenditure
    target_ledger["spent_usd"] = float(target_ledger["spent_usd"]) + float(actual_spent_usd)
    cap_overrun = (
        actual_spent_usd > rsv_amt + 1e-9
        or actual_spent_usd > float(target_rsv["approved_cost_cap_usd"]) + 1e-9
        or (target_ledger["spent_usd"] + target_ledger["reserved_usd"]) > float(target_ledger["limit_usd"]) + 1e-9
    )
    if cap_overrun:
        target_rsv["status"] = "overrun"
        target_ledger["overrun_locked"] = True
        return {
            "ok": False,
            "reason_code": "SETTLEMENT_COST_CAP_OVERRUN",
            "reservation_id": reservation_id,
            "overrun_locked": True,
            "spent_usd": target_ledger["spent_usd"],
            "reserved_usd": target_ledger["reserved_usd"],
        }

    target_rsv["status"] = "settled"
    return {
        "ok": True,
        "reason_code": "RESERVATION_SETTLED",
        "reservation_id": reservation_id,
        "overrun_locked": bool(target_ledger.get("overrun_locked", False)),
        "spent_usd": target_ledger["spent_usd"],
        "reserved_usd": target_ledger["reserved_usd"],
    }


def validate_semantics(
    payload: dict[str, Any],
    *,
    reference_time: datetime | None = None,
    governing_policy: dict[str, Any] | None = None,
    prior_verification_store: dict[str, dict[str, Any]] | None = None,
    require_policy_allow: bool = True,
    consume_approvals: bool = False,
) -> list[dict[str, str]]:
    """Run semantic cross-field checks beyond structural JSON Schema validation."""
    now = reference_time or datetime.now(timezone.utc)
    schema_uri = payload.get("schema", "")
    errors: list[dict[str, str]] = []

    if schema_uri == "urn:soc:contract:policy.v1":
        roles = payload.get("roles", {})
        principals = payload.get("principals", {})
        for pid, prec in principals.items():
            for rname in prec["assigned_roles"]:
                if rname not in roles:
                    errors.append({
                        "code": "UNDEFINED_PRINCIPAL_ROLE",
                        "message": f"Principal {pid!r} assigned undefined role {rname!r}.",
                    })
                elif prec["actor_kind"] not in roles[rname]["actor_kinds"]:
                    errors.append({
                        "code": "PRINCIPAL_ACTOR_KIND_ROLE_CONFLICT",
                        "message": f"Principal {pid!r} actor_kind {prec['actor_kind']!r} not allowed for role {rname!r}.",
                    })
        for rule in payload.get("rules", []):
            app_req = rule.get("approval_requirement")
            if app_req:
                for r_name in app_req["approver_roles"]:
                    if r_name not in roles:
                        errors.append({
                            "code": "UNDEFINED_APPROVER_ROLE",
                            "message": f"Rule {rule['rule_id']} references undefined approver role {r_name!r}.",
                        })
                    elif not roles[r_name]["can_approve"]:
                        errors.append({
                            "code": "NON_APPROVING_ROLE_IN_QUORUM",
                            "message": f"Role {r_name!r} has can_approve=false but is listed in approver_roles.",
                        })
        for dlg in payload.get("delegations") or []:
            if dlg["grantor_principal_id"] == dlg["grantee_principal_id"]:
                errors.append({
                    "code": "SELF_DELEGATION",
                    "message": f"Delegation {dlg['delegation_id']} has identical grantor and grantee.",
                })
            if parse_rfc3339(dlg["expires_at"]) <= parse_rfc3339(dlg["issued_at"]):
                errors.append({
                    "code": "INVALID_DELEGATION_WINDOW",
                    "message": f"Delegation {dlg['delegation_id']} expires_at <= issued_at.",
                })
        if "evaluation_request" in payload and not errors:
            result = evaluate_policy_request(payload, trusted_clock=now)
            if require_policy_allow and result["verdict"] != "ALLOW":
                errors.append({
                    "code": result["reason_code"],
                    "message": f"Policy evaluation returned {result['verdict']}: {result['detail']}",
                })

    elif schema_uri == "urn:soc:contract:worldview-node.v1":
        op = payload["operational_status"]
        obs = parse_rfc3339(op["observed_at"])
        if op["status"] == "live" and "evidence_digest" not in op:
            errors.append({
                "code": "UNGROUNDED_LIVE_STATUS",
                "message": "Status 'live' requires an immutable sha256 evidence_digest.",
            })
        age_s = (now - obs).total_seconds()
        if age_s < -60:
            errors.append({
                "code": "FUTURE_OBSERVATION_TIMESTAMP",
                "message": f"Node {payload['node_id']} observed_at is in the future relative to reference clock.",
            })
        elif age_s > op["freshness_ttl_seconds"]:
            errors.append({
                "code": "STALE_OPERATIONAL_STATUS",
                "message": f"Node {payload['node_id']} operational status exceeded freshness TTL.",
            })
        hit_ids = {h["target_node_id"] for h in payload["effects"]["hits"]}
        non_hit_ids = {nh["target_node_id"] for nh in payload["effects"]["does_not_hit"]}
        overlap = sorted(hit_ids & non_hit_ids)
        if overlap:
            errors.append({
                "code": "CONTRADICTORY_IMPACT_EDGES",
                "message": f"Nodes cannot be in both hits and does_not_hit: {overlap}",
            })

    elif schema_uri == "urn:soc:contract:context-pack.v1":
        globs = payload["exclusions"]["do_not_read_globs"]
        valid_globs = True
        for g in globs:
            try:
                validate_exclusion_glob(g)
            except ValueError as exc:
                valid_globs = False
                errors.append({"code": "INVALID_EXCLUSION_GLOB", "message": str(exc)})
        if valid_globs:
            for inp in payload["inputs"]:
                try:
                    if matches_any_exclusion(inp["locator"], globs, locator_type=inp["locator_type"]):
                        errors.append({
                            "code": "INPUT_VIOLATES_EXCLUSION",
                            "message": f"Input locator {inp['locator']!r} ({inp['locator_type']}) matches Do-Not-Read exclusion glob.",
                        })
                except ValueError as exc:
                    errors.append({"code": "UNSAFE_LOCATOR_PATH", "message": str(exc)})
            for retained in payload["handoff"]["retain_in_context"]:
                try:
                    if matches_any_exclusion(
                        retained["locator"],
                        globs,
                        locator_type=retained["locator_type"],
                    ):
                        errors.append({
                            "code": "HANDOFF_VIOLATES_EXCLUSION",
                            "message": f"Retained handoff path {retained['locator']!r} ({retained['locator_type']}) matches Do-Not-Read exclusion glob.",
                        })
                except ValueError as exc:
                    errors.append({"code": "UNSAFE_LOCATOR_PATH", "message": str(exc)})
        telemetry = payload.get("telemetry")
        if telemetry:
            total_tok = (
                telemetry["orientation_tokens"]
                + telemetry["execution_tokens"]
                + telemetry["verification_tokens"]
                + telemetry["recovery_tokens"]
            )
            if total_tok > payload["budget"]["max_context_tokens"]:
                errors.append({
                    "code": "CONTEXT_BUDGET_EXCEEDED",
                    "message": f"Telemetry tokens ({total_tok}) exceed budget ({payload['budget']['max_context_tokens']}).",
                })
            expected_rate = (
                (telemetry["accepted_outcomes_count"] * 1_000_000.0 / total_tok)
                if total_tok > 0
                else 0.0
            )
            if abs(telemetry["accepted_outcomes_per_million_tokens"] - expected_rate) > 1.0:
                errors.append({
                    "code": "TELEMETRY_RATE_MISMATCH",
                    "message": (
                        f"accepted_outcomes_per_million_tokens ({telemetry['accepted_outcomes_per_million_tokens']}) "
                        f"inconsistent with token total ({total_tok}, expected {expected_rate:.2f})."
                    ),
                })

    elif schema_uri == "urn:soc:contract:playbook.v1":
        steps = payload["steps"]
        step_ids = {s["step_id"] for s in steps}
        if len(step_ids) != len(steps):
            errors.append({
                "code": "DUPLICATE_PLAYBOOK_STEP_ID",
                "message": "Playbook step_ids must be unique.",
            })
        adj: dict[str, list[str]] = {}
        for step in steps:
            sid = step["step_id"]
            adj[sid] = list(step["depends_on"])
            for dep in step["depends_on"]:
                if dep not in step_ids:
                    errors.append({
                        "code": "UNDEFINED_STEP_DEPENDENCY",
                        "message": f"Step {sid!r} depends on undefined step {dep!r}.",
                    })
            diff = step.get("different_family_from_step")
            if diff is not None and (diff == sid or diff not in step_ids):
                errors.append({
                    "code": "INVALID_CROSS_FAMILY_STEP_REF",
                    "message": f"Step {sid!r} has invalid different_family_from_step {diff!r}.",
                })
        visiting: set[str] = set()
        visited: set[str] = set()

        def dfs(node: str) -> bool:
            if node in visiting:
                return True
            if node in visited:
                return False
            visiting.add(node)
            for dep in adj.get(node, []):
                if dep in adj and dfs(dep):
                    return True
            visiting.remove(node)
            visited.add(node)
            return False

        if any(dfs(sid) for sid in step_ids):
            errors.append({
                "code": "PLAYBOOK_STEP_CYCLE",
                "message": "Playbook steps contain a dependency cycle.",
            })

    elif schema_uri == "urn:soc:contract:verification-contract.v1":
        mg = payload["mutation_governance"]
        cid = payload["contract_id"]

        # Reject duplicate precondition, behavior, or negative_test IDs BEFORE computing snapshots!
        pre_ids = [p["id"] for p in payload["preconditions"]]
        bhv_ids = [b["behavior_id"] for b in payload["expected_behaviors"]]
        neg_ids = [n["negative_id"] for n in payload["negative_tests"]]
        if len(pre_ids) != len(set(pre_ids)) or len(bhv_ids) != len(set(bhv_ids)) or len(neg_ids) != len(set(neg_ids)):
            errors.append({
                "code": "DUPLICATE_VERIFICATION_ASSERTION_ID",
                "message": "Verification contract preconditions, expected_behaviors, and negative_tests must have unique IDs.",
            })
            return errors

        # Fail closed unless BOTH governing_policy AND prior_verification_store are supplied!
        if governing_policy is None:
            errors.append({
                "code": "MISSING_GOVERNING_POLICY_CONTEXT",
                "message": "Verification contract validation requires authoritative governing_policy (--governing-policy).",
            })
            return errors
        if prior_verification_store is None:
            errors.append({
                "code": "MISSING_PRIOR_STORE_CONTEXT",
                "message": "Verification contract validation requires authoritative prior_verification_store (--prior-store).",
            })
            return errors

        # Verify governing_policy_id and tenant equality against governing_policy!
        if mg["governing_policy_id"] != governing_policy["policy_id"]:
            errors.append({
                "code": "GOVERNING_POLICY_ID_MISMATCH",
                "message": f"Contract governing_policy_id {mg['governing_policy_id']!r} != policy_id {governing_policy['policy_id']!r}.",
            })
            return errors
        if payload["tenant_id"] != governing_policy["tenant_id"]:
            errors.append({
                "code": "GOVERNING_POLICY_TENANT_MISMATCH",
                "message": f"Contract tenant_id {payload['tenant_id']!r} != policy tenant_id {governing_policy['tenant_id']!r}.",
            })
            return errors

        pol_principals = governing_policy.get("principals", {})
        pol_roles = governing_policy.get("roles", {})
        approval_store = governing_policy.get("approval_store", {})

        # Verify author against authoritative principal registry
        auth_rec = pol_principals.get(mg["author_principal_id"])
        if (
            auth_rec is None
            or auth_rec["actor_kind"] != mg["author_actor_kind"]
            or auth_rec.get("model_family") != mg.get("author_model_family")
        ):
            errors.append({
                "code": "AUTHOR_PRINCIPAL_SPOOF_DETECTED",
                "message": "Verification contract author attributes do not match governing policy principals.",
            })
        if mg["author_actor_kind"] != "human" and not mg.get("author_model_family"):
            errors.append({
                "code": "MISSING_NONHUMAN_MODEL_FAMILY",
                "message": "Non-human author of verification contract must declare author_model_family.",
            })

        # Steady-state unchanged contract check: if `cid` already exists in `prior_verification_store` with
        # an identical canonical digest, accept without requiring or consuming a fresh approval!
        trusted_prior = prior_verification_store.get(cid)
        if (
            not errors
            and isinstance(trusted_prior, dict)
            and trusted_prior.get("contract_id") == cid
            and trusted_prior.get("tenant_id") == payload["tenant_id"]
            and canonical_contract_digest(payload) == canonical_contract_digest(trusted_prior)
        ):
            return errors

        # Resolve independent review approval from governing_policy.approval_store (required for BOTH initial_discovery AND contract_revision!)
        aid = mg["approval_id"]
        grant = approval_store.get(aid)
        rev_rec = None
        rev_role_def = None
        if grant is None or grant.get("target_kind") != "verification_contract" or grant.get("scoped_contract_id") != cid:
            errors.append({
                "code": "UNKNOWN_OR_FORGED_APPROVAL_ID",
                "message": f"Approval {aid!r} not found in governing_policy.approval_store for contract {cid}.",
            })
        else:
            if grant["consumed"]:
                errors.append({
                    "code": "APPROVAL_ALREADY_CONSUMED",
                    "message": f"Approval {aid!r} has already been consumed.",
                })
            if grant["approver_principal_id"] == mg["author_principal_id"]:
                errors.append({
                    "code": "SELF_APPROVED_VERIFICATION_MUTATION",
                    "message": "Verification contract cannot be approved by its author.",
                })
            rev_rec = pol_principals.get(grant["approver_principal_id"])
            rev_role_def = pol_roles.get(grant["approver_role"])
            if (
                rev_rec is None
                or grant["approver_role"] not in rev_rec["assigned_roles"]
                or rev_role_def is None
                or not rev_role_def["can_approve"]
                or not _tenant_allowed_for_policy(rev_rec["tenant_id"], governing_policy, shared_resource=False)
            ):
                errors.append({
                    "code": "UNAUTHORIZED_VERIFICATION_REVIEWER",
                    "message": "Reviewer fails authoritative principal/role/tenant check in governing policy.",
                })
            else:
                if rev_rec["actor_kind"] != "human" and not rev_rec.get("model_family"):
                    errors.append({
                        "code": "MISSING_NONHUMAN_MODEL_FAMILY",
                        "message": "Non-human reviewer of verification contract must have model_family in registry.",
                    })
                a_fam = mg.get("author_model_family")
                r_fam = rev_rec.get("model_family")
                if a_fam and r_fam and a_fam == r_fam:
                    errors.append({
                        "code": "SAME_FAMILY_VERIFICATION_MUTATION",
                        "message": "Verification contract requires cross-family review.",
                    })
            expected_digest = canonical_contract_digest(payload)
            if grant["approved_contract_digest"] != expected_digest:
                errors.append({
                    "code": "VERIFICATION_APPROVAL_DIGEST_MISMATCH",
                    "message": (
                        f"Store approval digest {grant['approved_contract_digest']} does not match "
                        f"contract digest {expected_digest}."
                    ),
                })
            if parse_rfc3339(grant["expires_at"]) <= now or parse_rfc3339(grant["issued_at"]) > now:
                errors.append({
                    "code": "EXPIRED_VERIFICATION_MODIFICATION_APPROVAL",
                    "message": "Verification contract approval in approval_store has expired.",
                })

        # Trusted prior store check: both existing contracts and explicit `"not_found"` absence must match!
        trusted_prior = prior_verification_store.get(cid)
        if mg["change_kind"] == "initial_discovery":
            if trusted_prior is not None:
                errors.append({
                    "code": "RELABELLED_INITIAL_DISCOVERY_BYPASS",
                    "message": f"Contract {cid} already exists in trusted store (v{trusted_prior['version']}); cannot use initial_discovery.",
                })
            elif consume_approvals and not errors and grant is not None:
                grant["consumed"] = True
            return errors

        # change_kind == "contract_revision": MUST exist in trusted prior store (never fall back to author snapshot!)
        if trusted_prior is None:
            errors.append({
                "code": "PRIOR_CONTRACT_NOT_IN_TRUSTED_STORE",
                "message": f"Contract revision for {cid} requires prior contract entry in trusted prior_verification_store.",
            })
            return errors

        authoritative_prior = compute_verification_snapshot(trusted_prior)
        if mg["prior_contract_snapshot"] != authoritative_prior:
            errors.append({
                "code": "TAMPERED_PRIOR_CONTRACT_SNAPSHOT",
                "message": "Declared prior_contract_snapshot diverges from trusted prior contract store.",
            })
        if authoritative_prior["version"] != mg["supersedes_contract_version"]:
            errors.append({
                "code": "PRIOR_SNAPSHOT_VERSION_MISMATCH",
                "message": "Trusted prior version does not match supersedes_contract_version.",
            })
        if parse_semver_tuple(payload["version"]) <= parse_semver_tuple(authoritative_prior["version"]):
            errors.append({
                "code": "NON_INCREMENTING_CONTRACT_VERSION",
                "message": f"Contract revision version {payload['version']} must strictly exceed prior version {authoritative_prior['version']}.",
            })

        # Comprehensive anti-weakening check including any added/removed/changed preconditions and safe_recovery!
        cur_snap = compute_verification_snapshot(payload)
        surface_changed = cur_snap["target_surface_digest"] != authoritative_prior["target_surface_digest"]
        missing_paths = sorted(set(authoritative_prior["covered_paths"]) - set(cur_snap["covered_paths"]))
        preconditions_mutated = cur_snap["precondition_digests"] != authoritative_prior["precondition_digests"]
        evidence_changed = cur_snap["evidence_requirements_digest"] != authoritative_prior["evidence_requirements_digest"]
        recovery_changed = cur_snap["safe_recovery_digest"] != authoritative_prior["safe_recovery_digest"]
        dropped_bhv = [
            bid for bid, bdig in authoritative_prior["behavior_digests"].items()
            if cur_snap["behavior_digests"].get(bid) != bdig
        ]
        dropped_neg = [
            nid for nid, ndig in authoritative_prior["negative_test_digests"].items()
            if cur_snap["negative_test_digests"].get(nid) != ndig
        ]
        weakened = bool(
            surface_changed
            or missing_paths
            or preconditions_mutated
            or evidence_changed
            or recovery_changed
            or dropped_bhv
            or dropped_neg
        )

        can_weaken = bool(
            rev_rec is not None
            and rev_role_def is not None
            and rev_role_def.get("can_approve")
            and rev_role_def.get("can_authorize_contract_weakening", False)
            and rev_rec["actor_kind"] == "human"
            and _tenant_allowed_for_policy(rev_rec["tenant_id"], governing_policy, shared_resource=False)
        )

        if weakened and not can_weaken:
            errors.append({
                "code": "WEAKENED_VERIFICATION_CONTRACT_DENIED",
                "message": (
                    f"Weakening or altering verification contract (surface_changed={surface_changed}, "
                    f"missing_paths={missing_paths}, preconditions_mutated={preconditions_mutated}, evidence_changed={evidence_changed}, "
                    f"recovery_changed={recovery_changed}, behaviors={dropped_bhv}, negative_tests={dropped_neg}) "
                    f"is prohibited without human governing-policy role carrying can_authorize_contract_weakening=true."
                ),
            })
        if consume_approvals and not errors and grant is not None:
            grant["consumed"] = True

    elif schema_uri == "urn:soc:contract:correction-rule.v1":
        level = payload["enforcement_level"]
        expected_rank = ENFORCEMENT_RANK_MAP[level]
        if payload["enforcement_rank"] != expected_rank:
            errors.append({
                "code": "ENFORCEMENT_RANK_MISMATCH",
                "message": f"Level {level!r} has rank {expected_rank}, got {payload['enforcement_rank']}.",
            })
        if expected_rank >= 2 and not payload.get("higher_levels_ruled_out_reason"):
            errors.append({
                "code": "MISSING_HIGHER_LEVEL_JUSTIFICATION",
                "message": "Enforcement ranks 2..9 must explain why higher structural levels were ruled out.",
            })
        exc = payload.get("prose_only_judgment_exception")
        if exc:
            if parse_rfc3339(exc["expires_at"]) <= now:
                errors.append({
                    "code": "EXPIRED_PROSE_EXCEPTION",
                    "message": "Prose-only judgment exception has expired; promote rule to structural check.",
                })
            if governing_policy is None:
                errors.append({
                    "code": "MISSING_GOVERNING_POLICY_CONTEXT",
                    "message": "Prose-only judgment exception requires authoritative governing_policy to verify approval_store.",
                })
            else:
                aid = exc["approval_id"]
                grant = governing_policy.get("approval_store", {}).get(aid)
                approver_rec = governing_policy["principals"].get(exc["approved_by_principal_id"])
                approver_role_def = (
                    governing_policy["roles"].get(grant.get("approver_role", ""))
                    if grant is not None
                    else None
                )
                if (
                    payload["tenant_id"] != governing_policy["tenant_id"]
                    or grant is None
                    or grant.get("target_kind") != "prose_exception"
                    or grant.get("scoped_rule_id") != payload["rule_id"]
                    or grant.get("approver_principal_id") != exc["approved_by_principal_id"]
                    or grant.get("consumed")
                    or parse_rfc3339(grant["expires_at"]) <= now
                    or parse_rfc3339(grant["issued_at"]) > now
                    or approver_rec is None
                    or approver_rec["actor_kind"] != "human"
                    or grant.get("approver_role") not in approver_rec["assigned_roles"]
                    or approver_role_def is None
                    or not approver_role_def.get("can_approve")
                    or not _tenant_allowed_for_policy(approver_rec["tenant_id"], governing_policy, shared_resource=False)
                ):
                    errors.append({
                        "code": "UNAUTHORIZED_PROSE_EXCEPTION_APPROVER",
                        "message": "Prose exception requires an unconsumed, non-expired human approval in governing_policy.approval_store.",
                    })
                elif grant.get("approved_rule_digest") != canonical_prose_rule_digest(payload):
                    errors.append({
                        "code": "PROSE_EXCEPTION_DIGEST_MISMATCH",
                        "message": "Prose exception rule content diverges from approved_rule_digest in approval_store.",
                    })
                elif consume_approvals and not errors and grant is not None:
                    grant["consumed"] = True

    return errors


def validate_contract(
    payload: dict[str, Any],
    *,
    registry: SchemaRegistry | None = None,
    reference_time: datetime | None = None,
    governing_policy: dict[str, Any] | None = None,
    prior_verification_store: dict[str, dict[str, Any]] | None = None,
    require_policy_allow: bool = True,
    consume_approvals: bool = False,
) -> dict[str, Any]:
    reg = registry or SchemaRegistry()
    schema_errors = reg.validate_schema(payload)
    if schema_errors:
        return {"ok": False, "stage": "schema", "errors": schema_errors}
    eval_clock = reference_time or datetime.now(timezone.utc)
    sem_errors = validate_semantics(
        payload,
        reference_time=eval_clock,
        governing_policy=governing_policy,
        prior_verification_store=prior_verification_store,
        require_policy_allow=require_policy_allow,
        consume_approvals=consume_approvals,
    )
    result: dict[str, Any] = {"ok": len(sem_errors) == 0, "errors": sem_errors}
    if sem_errors:
        result["stage"] = "semantics"
    if payload.get("schema") == "urn:soc:contract:policy.v1" and "evaluation_request" in payload:
        result["policy_evaluation"] = evaluate_policy_request(payload, trusted_clock=eval_clock)
    return result


def validate_bundle_cohesion(
    *,
    policy: dict[str, Any],
    worldview_nodes: list[dict[str, Any]],
    context_packs: list[dict[str, Any]],
    playbooks: list[dict[str, Any]],
    verifications: list[dict[str, Any]],
    corrections: list[dict[str, Any]],
    repo_root: Path | None = None,
    prior_verification_store: dict[str, dict[str, Any]] | None = None,
) -> list[dict[str, str]]:
    """Verify cross-contract referential integrity, tenant equality, permissions, and cost bounds."""
    errors: list[dict[str, str]] = []
    tenant_id = policy["tenant_id"]
    policy_ids = {policy["policy_id"]}
    principal_ids = set(policy["principals"].keys())
    all_allowed_actions = {
        act for r in policy["roles"].values() for act in r["allowed_actions"]
    }
    max_role_budget = max((r["max_budget_usd"] for r in policy["roles"].values()), default=0.0)

    wv_ids = {n["node_id"] for n in worldview_nodes}
    ctx_ids = {c["context_pack_id"] for c in context_packs}
    vfc_ids = {v["contract_id"] for v in verifications}

    if prior_verification_store is None:
        errors.append({
            "code": "MISSING_PRIOR_STORE_CONTEXT",
            "message": "Bundle cohesion validation requires an explicit prior_verification_store.",
        })
    else:
        reg = _get_default_schema_registry()
        for prior_cid, prior_doc in sorted(prior_verification_store.items()):
            if (
                not isinstance(prior_doc, dict)
                or prior_doc.get("schema") != "urn:soc:contract:verification-contract.v1"
                or prior_doc.get("contract_id") != prior_cid
                or bool(reg.validate_schema(prior_doc))
            ):
                errors.append({
                    "code": "MALFORMED_PRIOR_STORE_ENTRY",
                    "message": f"Trusted prior_verification_store entry {prior_cid!r} failed schema or key-id check.",
                })
                continue
            if prior_doc.get("tenant_id") == tenant_id and prior_cid not in vfc_ids:
                errors.append({
                    "code": "VERIFICATION_CONTRACT_DELETED_FROM_BUNDLE",
                    "message": f"Prior verification contract {prior_cid!r} for tenant {tenant_id!r} was deleted from bundle.",
                })

    for group_name, docs in (
        ("worldview", worldview_nodes),
        ("context-pack", context_packs),
        ("playbook", playbooks),
        ("verification-contract", verifications),
        ("correction-rule", corrections),
    ):
        for doc in docs:
            if doc["tenant_id"] != tenant_id:
                errors.append({
                    "code": "BUNDLE_TENANT_MISMATCH",
                    "message": f"{group_name} tenant_id {doc['tenant_id']!r} != policy tenant_id {tenant_id!r}.",
                })

    for n in worldview_nodes:
        nid = n["node_id"]
        if n["operational_status"]["owner_principal_id"] not in principal_ids:
            errors.append({
                "code": "DANGLING_PRINCIPAL_REF",
                "message": f"Worldview {nid} owner_principal_id is not registered in policy.principals.",
            })
        if n["provenance"]["owned_by"] not in principal_ids:
            errors.append({
                "code": "DANGLING_PRINCIPAL_REF",
                "message": f"Worldview {nid} provenance.owned_by is not registered in policy.principals.",
            })
        for pid in n["provenance"]["governed_by"]:
            if pid not in policy_ids:
                errors.append({
                    "code": "DANGLING_POLICY_REF",
                    "message": f"Worldview {nid} references unknown policy {pid!r}.",
                })
        for vid in n["provenance"]["verified_by"]:
            if vid not in vfc_ids:
                errors.append({
                    "code": "DANGLING_VERIFICATION_REF",
                    "message": f"Worldview {nid} references unknown verification contract {vid!r}.",
                })
        for dep in n["provenance"]["depends_on"]:
            if dep not in wv_ids:
                errors.append({
                    "code": "DANGLING_WORLDVIEW_REF",
                    "message": f"Worldview {nid} depends_on unknown node {dep!r}.",
                })
        if n["node_kind"] == "process" and "process_flow" in n:
            for c_ref in n["process_flow"]["consumes"]:
                if c_ref not in wv_ids:
                    errors.append({
                        "code": "DANGLING_WORLDVIEW_REF",
                        "message": f"Worldview {nid} process_flow.consumes unknown node {c_ref!r}.",
                    })
            for p_ref in n["process_flow"]["produces"]:
                if p_ref not in wv_ids:
                    errors.append({
                        "code": "DANGLING_WORLDVIEW_REF",
                        "message": f"Worldview {nid} process_flow.produces unknown node {p_ref!r}.",
                    })
        for hit in n["effects"]["hits"]:
            if hit["target_node_id"] not in wv_ids:
                errors.append({
                    "code": "DANGLING_WORLDVIEW_REF",
                    "message": f"Worldview {nid} hit references unknown node {hit['target_node_id']!r}.",
                })
            if hit["verification_contract_id"] not in vfc_ids:
                errors.append({
                    "code": "DANGLING_VERIFICATION_REF",
                    "message": f"Worldview {nid} hit references unknown verification {hit['verification_contract_id']!r}.",
                })
        for nh in n["effects"]["does_not_hit"]:
            if nh["target_node_id"] not in wv_ids:
                errors.append({
                    "code": "DANGLING_WORLDVIEW_REF",
                    "message": f"Worldview {nid} does_not_hit references unknown node {nh['target_node_id']!r}.",
                })

    for cp in context_packs:
        if cp["verification"]["verification_contract_id"] not in vfc_ids:
            errors.append({
                "code": "DANGLING_VERIFICATION_REF",
                "message": f"Context pack {cp['context_pack_id']} references unknown verification contract.",
            })

    for pb in playbooks:
        pbid = pb["playbook_id"]
        for perm in pb["required_permissions"]:
            if perm not in all_allowed_actions:
                errors.append({
                    "code": "UNGRANTABLE_PLAYBOOK_PERMISSION",
                    "message": f"Playbook {pbid} requires permission {perm!r} not granted to any role in policy.",
                })
        if pb["cost_bounds"]["max_cost_usd"] > max_role_budget + 1e-9:
            errors.append({
                "code": "PLAYBOOK_COST_EXCEEDS_POLICY_CEILING",
                "message": f"Playbook {pbid} max_cost_usd exceeds policy role budget ceiling.",
            })
        for ev in pb["evidence_requirements"]:
            if ev["verification_contract_id"] not in vfc_ids:
                errors.append({
                    "code": "DANGLING_VERIFICATION_REF",
                    "message": f"Playbook {pbid} references unknown verification contract {ev['verification_contract_id']!r}.",
                })
        for st in pb["steps"]:
            if st["context_pack_id"] not in ctx_ids:
                errors.append({
                    "code": "DANGLING_CONTEXT_PACK_REF",
                    "message": f"Playbook {pbid} step {st['step_id']} references unknown context_pack_id.",
                })

    for vf in verifications:
        mg = vf["mutation_governance"]
        if mg["governing_policy_id"] not in policy_ids:
            errors.append({
                "code": "DANGLING_POLICY_REF",
                "message": f"Verification {vf['contract_id']} references unknown governing_policy_id.",
            })
        if mg["author_principal_id"] not in principal_ids:
            errors.append({
                "code": "DANGLING_PRINCIPAL_REF",
                "message": f"Verification {vf['contract_id']} author_principal_id not in policy.principals.",
            })

    if repo_root is not None:
        for cr in corrections:
            art = repo_root / cr["enforcement_binding"]["artifact_path"]
            tst = repo_root / cr["regression_proof"]["test_path"]
            fix = repo_root / cr["regression_proof"]["historical_failure_fixture"]
            if not art.is_file() or not tst.is_file() or not fix.is_file():
                errors.append({
                    "code": "MISSING_CORRECTION_PROOF_FILE",
                    "message": f"Correction rule {cr['rule_id']} references nonexistent artifact, test, or failure fixture path.",
                })

    return errors


def expand_adversarial_fixture(wrapper: dict[str, Any], examples: dict[str, Any]) -> dict[str, Any]:
    """Expand fixture-only edits against named valid examples, never filesystem paths.

    Each edit has a path of dictionary keys or list indices. A value sets that
    field, and omitting the value removes it. Lists of different lengths are
    replaced whole. Check the original document digest before validation so
    edits to shared examples cannot silently change the rejection being tested.
    """
    if "base_fixture" not in wrapper:
        return wrapper["document"]
    if "document" in wrapper:
        raise ValueError("fixture cannot specify both a document and a base")
    document = copy.deepcopy(examples[wrapper["base_fixture"]])
    for edit in wrapper["edits"]:
        *parents, field = edit["path"]
        target = document
        for key in parents:
            target = target[key]
        if "value" in edit:
            target[field] = edit["value"]
        else:
            del target[field]
    encoded = json.dumps(document, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != wrapper["document_sha256"]:
        raise ValueError("expanded fixture does not match its original document")
    return document


def run_fixture_suite(fixture_dir: Path) -> dict[str, Any]:
    reg = SchemaRegistry()
    ref_time = datetime(2026, 12, 25, 6, 0, 0, tzinfo=timezone.utc)
    valid_dir = fixture_dir / "valid"
    adv_dir = fixture_dir / "adversarial"
    prior_store_path = fixture_dir / "prior_store.json"

    results: list[dict[str, Any]] = []
    passed = 0
    failed = 0

    valid_policy_path = valid_dir / "01_policy.v1.json"
    governing_pol = (
        strict_json_loads(valid_policy_path.read_text(encoding="utf-8"))
        if valid_policy_path.is_file()
        else None
    )
    prior_store: dict[str, dict[str, Any]] | None = (
        strict_json_loads(prior_store_path.read_text(encoding="utf-8"))
        if prior_store_path.is_file()
        else None
    )

    examples = {}
    for path in sorted(valid_dir.glob("*.json")):
        doc = strict_json_loads(path.read_text(encoding="utf-8"))
        examples[path.name] = copy.deepcopy(doc)
        res = validate_contract(
            doc,
            registry=reg,
            reference_time=ref_time,
            governing_policy=governing_pol,
            prior_verification_store=prior_store,
            require_policy_allow=True,
        )
        ok = res["ok"] is True
        passed += int(ok)
        failed += int(not ok)
        results.append({
            "fixture": path.name,
            "kind": "valid",
            "passed": ok,
            "errors": res["errors"],
        })

    for path in sorted(adv_dir.glob("*.json")):
        raw = path.read_text(encoding="utf-8")
        try:
            wrapper = strict_json_loads(raw)
        except ValueError:
            wrapper = json.loads(raw)
        expected_code = wrapper["expected_rejection_code"]
        require_allow = bool(wrapper.get("require_policy_allow", True))
        use_gov_pol = governing_pol if wrapper.get("use_governing_policy", True) else None
        use_prior = prior_store if wrapper.get("use_prior_store", True) else None
        doc = expand_adversarial_fixture(wrapper, examples)
        res = validate_contract(
            doc,
            registry=reg,
            reference_time=ref_time,
            governing_policy=use_gov_pol,
            prior_verification_store=use_prior,
            require_policy_allow=require_allow,
        )
        observed_codes = [e["code"] for e in res["errors"]]
        ok = (res["ok"] is False) and (expected_code in observed_codes)
        passed += int(ok)
        failed += int(not ok)
        results.append({
            "fixture": path.name,
            "kind": "adversarial",
            "expected_rejection_code": expected_code,
            "observed_codes": observed_codes,
            "passed": ok,
        })

    return {
        "ok": failed == 0 and passed > 0,
        "total": passed + failed,
        "passed": passed,
        "failed": failed,
        "results": results,
    }


def _replace_kv_credential(match: re.Match[str]) -> str:
    kq = match.group("kq")
    key = match.group("key")
    sep = match.group("sep")
    val = match.group("val")
    unquoted_val = val[1:-1] if len(val) >= 2 and val[0] == val[-1] and val[0] in ("\"", "'") else val
    if _REDACTED_MARKER_RE.fullmatch(unquoted_val):
        return match.group(0)
    if kq:
        quote_char = val[0] if len(val) >= 2 and val[0] == val[-1] and val[0] in ("\"", "'") else kq
        return f"{kq}{key}{kq}{sep}{quote_char}[redacted]{quote_char}"
    if len(val) >= 2 and val[0] == val[-1] and val[0] in ("\"", "'"):
        return f"{key}{sep}{val[0]}[redacted]{val[0]}"
    return f"{key}=[redacted]"


def _replace_auth_scheme(match: re.Match[str]) -> str:
    val = match.group("val")
    unquoted_val = val[1:-1] if len(val) >= 2 and val[0] == val[-1] and val[0] in ("\"", "'") else val
    if _REDACTED_MARKER_RE.fullmatch(unquoted_val):
        return match.group(0)
    return f"{match.group('scheme')}=[redacted]"


def _replace_cli_flag(match: re.Match[str]) -> str:
    val = match.group("val")
    unquoted_val = val[1:-1] if len(val) >= 2 and val[0] == val[-1] and val[0] in ("\"", "'") else val
    if val.startswith("-") or _REDACTED_MARKER_RE.fullmatch(unquoted_val):
        return match.group(0)
    return f"{match.group('flag')} [redacted]"


def _replace_header_line(match: re.Match[str]) -> str:
    val = match.group("hval").strip()
    if _REDACTED_MARKER_RE.fullmatch(val):
        return match.group(0)
    return f"{match.group('hkey')}=[redacted]"


def redact_receipt_excerpt(text: str, *, max_chars: int = RED_GREEN_MAX_EXCERPT_CHARS) -> str:
    """Idempotently redact credentials, tokens, PEM blocks, URLs, and emails from receipt text and bound length."""
    cleaned = "".join(ch for ch in str(text) if ch in ("\n", "\t") or ord(ch) >= 32)
    cleaned = _RECEIPT_PEM_BLOCK_RE.sub("[redacted-pem]", cleaned)
    cleaned = _RECEIPT_PEM_UNTERM_RE.sub("[redacted-pem]", cleaned)
    cleaned = _RECEIPT_URL_CRED_RE.sub(r"\1[redacted-credentials]@", cleaned)
    cleaned = _RECEIPT_HEADER_LINE_RE.sub(_replace_header_line, cleaned)
    cleaned = _RECEIPT_KV_CREDENTIAL_RE.sub(_replace_kv_credential, cleaned)
    cleaned = _RECEIPT_AUTH_SCHEME_RE.sub(_replace_auth_scheme, cleaned)
    cleaned = _RECEIPT_CLI_FLAG_RE.sub(_replace_cli_flag, cleaned)
    cleaned = _RECEIPT_BARE_GITHUB_RE.sub("[redacted-token]", cleaned)
    cleaned = _RECEIPT_BARE_SK_RE.sub("[redacted-token]", cleaned)
    cleaned = _RECEIPT_BARE_AWS_KEY_RE.sub("[redacted-token]", cleaned)
    cleaned = _RECEIPT_BARE_SLACK_RE.sub("[redacted-token]", cleaned)
    cleaned = _RECEIPT_BARE_JWT_RE.sub("[redacted-jwt]", cleaned)
    cleaned = _RECEIPT_EMAIL_RE.sub("[redacted-email]", cleaned)
    if max_chars > 0 and len(cleaned) > max_chars:
        return cleaned[-max_chars:]
    return cleaned


def redact_receipt_command(command: list[str]) -> list[str]:
    """Idempotently redact credentialed URLs, headers, env assignments, and secret flag values in argv."""
    redacted: list[str] = []
    redact_next = False
    is_curl = bool(command) and Path(str(command[0])).name == "curl"
    for part in command:
        text = str(part)
        if redact_next:
            redact_next = False
            if _REDACTED_MARKER_RE.fullmatch(text):
                redacted.append(text)
            else:
                redacted.append("[redacted]")
            continue
        if (
            _SENSITIVE_CLI_FLAG_ONLY_RE.fullmatch(text)
            or text.lower() in ("bearer", "basic", "--user")
            or (is_curl and text == "-u")
        ):
            redacted.append(text)
            redact_next = True
            continue
        if is_curl and text.startswith("-u") and len(text) > 2:
            tail = text[2:]
            redacted.append(text if _REDACTED_MARKER_RE.fullmatch(tail) else "-u[redacted]")
            continue
        redacted.append(redact_receipt_excerpt(text, max_chars=0))
    return redacted


def _red_green_receipt_digest(receipt: dict[str, Any]) -> str:
    sanitized = copy.deepcopy(receipt)
    sanitized.pop("receipt_digest", None)
    return canonical_item_digest(sanitized)


def build_red_green_receipt(
    *,
    before_command: list[str],
    before_exit_code: int,
    before_output: str,
    before_captured_at: str,
    base_sha: str,
    after_command: list[str],
    after_exit_code: int,
    after_output: str,
    after_captured_at: str,
    head_sha: str,
    verification_contract_id: str | None = None,
    surface_kind: str | None = None,
    ticket_ref: str | None = None,
) -> dict[str, Any]:
    """Construct a canonical-digest Red-to-Green transition receipt bound to an exact HEAD SHA.

    Note: `receipt_digest` is an unkeyed SHA-256 canonical integrity digest (it detects accidental
    corruption or un-recomputed edits; provenance requires control-plane storage or external signing).
    """
    norm_base = str(base_sha).strip().lower()
    norm_head = str(head_sha).strip().lower()
    raw_before_cmd = [str(part) for part in before_command]
    raw_after_cmd = [str(part) for part in after_command]
    receipt: dict[str, Any] = {
        "schema": RED_GREEN_RECEIPT_SCHEMA,
        "exact_head_sha": norm_head,
        "before_fail": {
            "command": redact_receipt_command(raw_before_cmd),
            "command_sha256": canonical_item_digest(raw_before_cmd),
            "exit_code": before_exit_code,
            "output_sha256": "sha256:" + hashlib.sha256(str(before_output).encode("utf-8")).hexdigest(),
            "output_excerpt": redact_receipt_excerpt(before_output),
            "captured_at": str(before_captured_at),
            "base_sha": norm_base,
        },
        "after_pass": {
            "command": redact_receipt_command(raw_after_cmd),
            "command_sha256": canonical_item_digest(raw_after_cmd),
            "exit_code": after_exit_code,
            "output_sha256": "sha256:" + hashlib.sha256(str(after_output).encode("utf-8")).hexdigest(),
            "output_excerpt": redact_receipt_excerpt(after_output),
            "captured_at": str(after_captured_at),
            "head_sha": norm_head,
        },
    }
    if verification_contract_id is not None:
        receipt["verification_contract_id"] = str(verification_contract_id)
    if surface_kind is not None:
        receipt["surface_kind"] = str(surface_kind)
    if ticket_ref is not None:
        receipt["ticket_ref"] = str(ticket_ref)
    receipt["receipt_digest"] = _red_green_receipt_digest(receipt)
    return receipt


def _is_valid_command_list(value: Any) -> bool:
    return (
        isinstance(value, list)
        and bool(value)
        and all(isinstance(part, str) and bool(part) and "\0" not in part for part in value)
    )


def validate_red_green_receipt(
    receipt: Any,
    *,
    expected_head_sha: str | None = None,
    verification_contract: dict[str, Any] | None = None,
    reference_time: datetime | None = None,
) -> dict[str, Any]:
    """Fail-closed validation of a `urn:soc:receipt:red-to-green.v1` transition receipt."""
    if reference_time is not None and (not isinstance(reference_time, datetime) or reference_time.tzinfo is None):
        raise ValueError("reference_time must be a timezone-aware UTC datetime when provided")
    now = reference_time or datetime.now(timezone.utc)

    errors: list[dict[str, str]] = []
    if not isinstance(receipt, dict):
        return {
            "ok": False,
            "errors": [{"code": "INVALID_RECEIPT_TYPE", "message": "Receipt must be a JSON object."}],
        }
    non_finite = find_non_finite_numbers(receipt)
    if non_finite:
        return {
            "ok": False,
            "errors": [
                {
                    "code": "NON_FINITE_NUMBER",
                    "message": f"Non-finite number prohibited at {', '.join(non_finite)}",
                }
            ],
        }

    if receipt.get("schema") != RED_GREEN_RECEIPT_SCHEMA:
        errors.append({
            "code": "INVALID_RECEIPT_SCHEMA",
            "message": f"Expected schema {RED_GREEN_RECEIPT_SCHEMA!r}, got {receipt.get('schema')!r}.",
        })

    unknown_top = sorted(set(receipt.keys()) - _RED_GREEN_TOP_KEYS)
    if unknown_top:
        errors.append({
            "code": "UNKNOWN_RECEIPT_FIELDS",
            "message": f"Unexpected top-level receipt fields: {unknown_top}",
        })

    exact_head = receipt.get("exact_head_sha")
    if not isinstance(exact_head, str) or GIT_SHA_40_RE.fullmatch(exact_head) is None:
        errors.append({
            "code": "INVALID_HEAD_SHA",
            "message": f"exact_head_sha must be a 40-character lowercase hex git SHA, got {exact_head!r}.",
        })
    elif expected_head_sha is not None:
        norm_expected = expected_head_sha.strip().lower()
        if GIT_SHA_40_RE.fullmatch(norm_expected) is None or exact_head != norm_expected:
            errors.append({
                "code": "HEAD_SHA_MISMATCH",
                "message": f"Receipt exact_head_sha {exact_head!r} != expected HEAD SHA {norm_expected!r}.",
            })

    before = receipt.get("before_fail")
    after = receipt.get("after_pass")
    before_dt: datetime | None = None
    after_dt: datetime | None = None
    before_cmd_valid = False
    after_cmd_valid = False
    before_base_valid: str | None = None

    if not isinstance(before, dict):
        errors.append({
            "code": "MISSING_BEFORE_FAIL_BLOCK",
            "message": "before_fail object is required.",
        })
    else:
        unknown_before = sorted(set(before.keys()) - _RED_GREEN_BEFORE_KEYS)
        if unknown_before:
            errors.append({
                "code": "UNKNOWN_RECEIPT_FIELDS",
                "message": f"Unexpected before_fail fields: {unknown_before}",
            })
        before_cmd_valid = _is_valid_command_list(before.get("command"))
        if not before_cmd_valid:
            errors.append({
                "code": "INVALID_RECEIPT_COMMAND",
                "message": "before_fail.command must be a non-empty list of non-empty strings.",
            })
        elif redact_receipt_command(before["command"]) != before["command"]:
            errors.append({
                "code": "UNREDACTED_SECRET_IN_RECEIPT",
                "message": "before_fail.command contains unredacted credentials, PII, or control characters.",
            })
        b_rc = before.get("exit_code")
        if isinstance(b_rc, bool) or not isinstance(b_rc, int) or b_rc == 0:
            errors.append({
                "code": "BEFORE_RUN_NOT_FAILING",
                "message": f"before_fail.exit_code must be a non-zero integer, got {b_rc!r}.",
            })
        elif is_non_proving_before_exit_code(b_rc, before["command"] if before_cmd_valid else None):
            errors.append({
                "code": "NON_PROVING_BEFORE_EXIT_CODE",
                "message": (
                    f"before_fail.exit_code {b_rc} indicates timeout/signal/harness error "
                    "and does not prove a bug reproduction."
                ),
            })
        if "command_sha256" in before:
            b_cmd_sha = before.get("command_sha256")
            if not isinstance(b_cmd_sha, str) or SHA256_DIGEST_RE.fullmatch(b_cmd_sha) is None:
                errors.append({
                    "code": "INVALID_COMMAND_DIGEST",
                    "message": f"before_fail.command_sha256 must be sha256:<64-hex>, got {b_cmd_sha!r}.",
                })
        b_sha = before.get("output_sha256")
        if not isinstance(b_sha, str) or SHA256_DIGEST_RE.fullmatch(b_sha) is None:
            errors.append({
                "code": "INVALID_OUTPUT_DIGEST",
                "message": f"before_fail.output_sha256 must be sha256:<64-hex>, got {b_sha!r}.",
            })
        b_exc = before.get("output_excerpt")
        if not isinstance(b_exc, str) or not b_exc.strip():
            errors.append({
                "code": "MISSING_BEFORE_OUTPUT_EXCERPT",
                "message": "before_fail.output_excerpt must be a non-empty failure output excerpt.",
            })
        else:
            if len(b_exc) > RED_GREEN_MAX_EXCERPT_CHARS:
                errors.append({
                    "code": "EXCERPT_TOO_LONG",
                    "message": f"before_fail.output_excerpt exceeds {RED_GREEN_MAX_EXCERPT_CHARS} characters.",
                })
            if redact_receipt_excerpt(b_exc, max_chars=0) != b_exc:
                errors.append({
                    "code": "UNREDACTED_SECRET_IN_RECEIPT",
                    "message": "before_fail.output_excerpt contains unredacted credentials, PII, or control characters.",
                })
        b_base = before.get("base_sha")
        if not isinstance(b_base, str) or GIT_SHA_40_RE.fullmatch(b_base) is None:
            errors.append({
                "code": "INVALID_BASE_SHA",
                "message": f"before_fail.base_sha must be a 40-character lowercase hex git SHA, got {b_base!r}.",
            })
        else:
            before_base_valid = b_base
        try:
            before_dt = parse_rfc3339(before.get("captured_at", ""))
        except ValueError as exc:
            errors.append({"code": "INVALID_RECEIPT_TIMESTAMP", "message": f"before_fail: {exc}"})

    if not isinstance(after, dict):
        errors.append({
            "code": "MISSING_AFTER_PASS_BLOCK",
            "message": "after_pass object is required.",
        })
    else:
        unknown_after = sorted(set(after.keys()) - _RED_GREEN_AFTER_KEYS)
        if unknown_after:
            errors.append({
                "code": "UNKNOWN_RECEIPT_FIELDS",
                "message": f"Unexpected after_pass fields: {unknown_after}",
            })
        after_cmd_valid = _is_valid_command_list(after.get("command"))
        if not after_cmd_valid:
            errors.append({
                "code": "INVALID_RECEIPT_COMMAND",
                "message": "after_pass.command must be a non-empty list of non-empty strings.",
            })
        elif redact_receipt_command(after["command"]) != after["command"]:
            errors.append({
                "code": "UNREDACTED_SECRET_IN_RECEIPT",
                "message": "after_pass.command contains unredacted credentials, PII, or control characters.",
            })
        if "command_sha256" in after:
            a_cmd_sha = after.get("command_sha256")
            if not isinstance(a_cmd_sha, str) or SHA256_DIGEST_RE.fullmatch(a_cmd_sha) is None:
                errors.append({
                    "code": "INVALID_COMMAND_DIGEST",
                    "message": f"after_pass.command_sha256 must be sha256:<64-hex>, got {a_cmd_sha!r}.",
                })
        a_rc = after.get("exit_code")
        if isinstance(a_rc, bool) or not isinstance(a_rc, int) or a_rc != 0:
            errors.append({
                "code": "AFTER_RUN_NOT_PASSING",
                "message": f"after_pass.exit_code must be 0, got {a_rc!r}.",
            })
        a_sha = after.get("output_sha256")
        if not isinstance(a_sha, str) or SHA256_DIGEST_RE.fullmatch(a_sha) is None:
            errors.append({
                "code": "INVALID_OUTPUT_DIGEST",
                "message": f"after_pass.output_sha256 must be sha256:<64-hex>, got {a_sha!r}.",
            })
        a_exc = after.get("output_excerpt")
        if not isinstance(a_exc, str) or not a_exc.strip():
            errors.append({
                "code": "MISSING_AFTER_OUTPUT_EXCERPT",
                "message": "after_pass.output_excerpt must be a non-empty passing output excerpt.",
            })
        else:
            if len(a_exc) > RED_GREEN_MAX_EXCERPT_CHARS:
                errors.append({
                    "code": "EXCERPT_TOO_LONG",
                    "message": f"after_pass.output_excerpt exceeds {RED_GREEN_MAX_EXCERPT_CHARS} characters.",
                })
            if redact_receipt_excerpt(a_exc, max_chars=0) != a_exc:
                errors.append({
                    "code": "UNREDACTED_SECRET_IN_RECEIPT",
                    "message": "after_pass.output_excerpt contains unredacted credentials, PII, or control characters.",
                })
        a_head = after.get("head_sha")
        if not isinstance(a_head, str) or GIT_SHA_40_RE.fullmatch(a_head) is None:
            errors.append({
                "code": "INVALID_HEAD_SHA",
                "message": f"after_pass.head_sha must be a 40-character lowercase hex git SHA, got {a_head!r}.",
            })
        elif isinstance(exact_head, str) and a_head != exact_head:
            errors.append({
                "code": "AFTER_HEAD_SHA_MISMATCH",
                "message": f"after_pass.head_sha {a_head!r} != exact_head_sha {exact_head!r}.",
            })
        try:
            after_dt = parse_rfc3339(after.get("captured_at", ""))
        except ValueError as exc:
            errors.append({"code": "INVALID_RECEIPT_TIMESTAMP", "message": f"after_pass: {exc}"})

    if before_cmd_valid and after_cmd_valid and before["command"] != after["command"]:
        errors.append({
            "code": "COMMAND_MISMATCH",
            "message": "before_fail.command and after_pass.command must match to prove the same check transitioned.",
        })
    b_cmd_sha = before.get("command_sha256") if isinstance(before, dict) else None
    a_cmd_sha = after.get("command_sha256") if isinstance(after, dict) else None
    if not isinstance(b_cmd_sha, str) or not isinstance(a_cmd_sha, str):
        errors.append({
            "code": "COMMAND_MISMATCH",
            "message": "command_sha256 is required on both before_fail and after_pass.",
        })
    elif b_cmd_sha != a_cmd_sha:
        errors.append({
            "code": "COMMAND_MISMATCH",
            "message": "before_fail.command_sha256 and after_pass.command_sha256 must match to prove the same check transitioned.",
        })

    if (
        before_base_valid is not None
        and isinstance(exact_head, str)
        and GIT_SHA_40_RE.fullmatch(exact_head) is not None
        and before_base_valid == exact_head
    ):
        errors.append({
            "code": "UNCHANGED_COMMIT_SHA",
            "message": "before_fail.base_sha must differ from exact_head_sha to prove a code revision transitioned the check.",
        })

    if before_dt is not None and after_dt is not None and after_dt < before_dt:
        errors.append({
            "code": "RECEIPT_CHRONOLOGY_INVALID",
            "message": "after_pass.captured_at must be >= before_fail.captured_at.",
        })
    if (
        (before_dt is not None and (before_dt - now).total_seconds() > 300)
        or (after_dt is not None and (after_dt - now).total_seconds() > 300)
    ):
        errors.append({
            "code": "FUTURE_RECEIPT_TIMESTAMP",
            "message": "Receipt timestamp exceeds reference_time by more than 300s.",
        })

    if (
        isinstance(before, dict)
        and isinstance(after, dict)
        and isinstance(before.get("output_sha256"), str)
        and isinstance(after.get("output_sha256"), str)
        and before["output_sha256"] == after["output_sha256"]
    ):
        errors.append({
            "code": "UNCHANGED_OUTPUT_DIGEST",
            "message": "before_fail.output_sha256 and after_pass.output_sha256 must differ to prove behavioral transition.",
        })

    declared_digest = receipt.get("receipt_digest")
    if not isinstance(declared_digest, str) or SHA256_DIGEST_RE.fullmatch(declared_digest) is None:
        errors.append({
            "code": "MISSING_OR_INVALID_RECEIPT_DIGEST",
            "message": "receipt_digest must be a sha256:<64-hex> canonical digest.",
        })
    else:
        expected_digest = _red_green_receipt_digest(receipt)
        if declared_digest != expected_digest:
            errors.append({
                "code": "RECEIPT_DIGEST_MISMATCH",
                "message": "receipt_digest does not match canonical receipt content (modified or corrupted).",
            })

    for opt_key in ("verification_contract_id", "surface_kind", "ticket_ref"):
        if opt_key in receipt:
            opt_val = receipt[opt_key]
            if not isinstance(opt_val, str) or not opt_val.strip():
                errors.append({
                    "code": "INVALID_OPTIONAL_FIELD",
                    "message": f"{opt_key} must be a non-empty string when present.",
                })

    if verification_contract is not None:
        if (
            not isinstance(verification_contract, dict)
            or verification_contract.get("schema") != "urn:soc:contract:verification-contract.v1"
            or bool(_get_default_schema_registry().validate_schema(verification_contract))
        ):
            errors.append({
                "code": "INVALID_VERIFICATION_CONTRACT",
                "message": "Provided verification_contract failed verification-contract.v1 schema validation.",
            })
        else:
            vfc_id = verification_contract.get("contract_id")
            if not isinstance(vfc_id, str) or receipt.get("verification_contract_id") != vfc_id:
                errors.append({
                    "code": "VERIFICATION_CONTRACT_ID_MISMATCH",
                    "message": (
                        f"Receipt verification_contract_id {receipt.get('verification_contract_id')!r} "
                        f"!= verification contract id {vfc_id!r}."
                    ),
                })
            target_surface = verification_contract["target_surface"]
            expected_surface_kind = target_surface["surface_kind"]
            if receipt.get("surface_kind") != expected_surface_kind:
                errors.append({
                    "code": "VERIFICATION_SURFACE_KIND_MISMATCH",
                    "message": (
                        f"Receipt surface_kind {receipt.get('surface_kind')!r} "
                        f"!= verification contract target_surface.surface_kind {expected_surface_kind!r}."
                    ),
                })
            expected_drive_cmd = redact_receipt_command(target_surface["drive_command"])
            expected_drive_sha = canonical_item_digest([str(part) for part in target_surface["drive_command"]])
            if (
                (before_cmd_valid and before["command"] != expected_drive_cmd)
                or (after_cmd_valid and after["command"] != expected_drive_cmd)
                or (
                    isinstance(before, dict)
                    and isinstance(before.get("command_sha256"), str)
                    and before["command_sha256"] != expected_drive_sha
                )
                or (
                    isinstance(after, dict)
                    and isinstance(after.get("command_sha256"), str)
                    and after["command_sha256"] != expected_drive_sha
                )
            ):
                errors.append({
                    "code": "VERIFICATION_COMMAND_MISMATCH",
                    "message": (
                        f"Receipt command does not match verification contract drive_command {expected_drive_cmd!r}."
                    ),
                })

    return {
        "ok": len(errors) == 0,
        "exact_head_sha": exact_head if isinstance(exact_head, str) else None,
        "receipt_digest": declared_digest if isinstance(declared_digest, str) else None,
        "errors": errors,
    }


class _ClockOverrideNotAuthorized(Exception):
    """Raised when --reference-time is passed without SOC_ALLOW_CLOCK_OVERRIDE=1."""


def _resolve_cli_reference_time(raw_override: str | None, *, require_opt_in: bool) -> datetime:
    if raw_override is None:
        return datetime.now(timezone.utc)
    if require_opt_in and os.environ.get("SOC_ALLOW_CLOCK_OVERRIDE") != "1":
        raise _ClockOverrideNotAuthorized(
            "CLOCK_OVERRIDE_NOT_AUTHORIZED: --reference-time requires SOC_ALLOW_CLOCK_OVERRIDE=1 "
            "(test-harness opt-in only; untrusted callers must not control the clock)."
        )
    return parse_rfc3339(raw_override)


def _persist_policy_state_atomic(policy_path: Path, trusted_regs: dict[str, Any]) -> None:
    if policy_path.is_symlink():
        raise OSError(f"Refusing to overwrite symlinked policy state file: {policy_path}")
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            dir=policy_path.parent,
            prefix=f".{policy_path.name}.",
            suffix=".tmp",
            delete=False,
        ) as tmp_fh:
            tmp_path = Path(tmp_fh.name)
            json.dump(trusted_regs, tmp_fh, indent=2, sort_keys=True)
            tmp_fh.write("\n")
            tmp_fh.flush()
            os.fsync(tmp_fh.fileno())
        os.replace(tmp_path, policy_path)
    except BaseException:
        if tmp_path is not None and tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass
        raise


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SOC Core Contract Validator & Fixture Runner")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_val = sub.add_parser("validate", help="Validate one or more contract JSON files")
    p_val.add_argument("files", nargs="+", type=Path)
    p_val.add_argument("--governing-policy", type=Path, default=None, help="Authoritative policy.v1 JSON file")
    p_val.add_argument("--prior-store", type=Path, default=None, help="Trusted prior verification store JSON")
    p_val.add_argument("--reference-time", type=str, default=None, help="Optional RFC-3339 UTC clock override")
    p_val.add_argument(
        "--allow-policy-deny",
        action="store_true",
        help="Validate policy schema/structure only without requiring evaluation_request verdict == ALLOW",
    )
    p_val.add_argument("--json", action="store_true")

    p_eval = sub.add_parser(
        "evaluate-policy",
        help="Evaluate an untrusted caller request against an authoritative policy.v1 registry",
    )
    p_eval.add_argument("--policy", required=True, type=Path, help="Authoritative policy.v1 JSON file")
    p_eval.add_argument("--request", required=True, type=str, help="Untrusted request JSON path (or '-' for stdin)")
    p_eval.add_argument(
        "--reference-time",
        type=str,
        default=None,
        help="Test-only RFC-3339 UTC clock override (requires SOC_ALLOW_CLOCK_OVERRIDE=1)",
    )
    p_eval.add_argument(
        "--commit",
        action="store_true",
        help="Persist single-use approval consumption and budget reservation atomically back to --policy under an exclusive file lock",
    )
    p_eval.add_argument("--json", action="store_true")

    p_rg = sub.add_parser(
        "verify-red-green-receipt",
        help="Validate a Red-to-Green transition receipt bound to an exact HEAD SHA",
    )
    p_rg.add_argument("receipt", type=str, help="Receipt JSON path (or '-' for stdin)")
    p_rg.add_argument("--expected-head-sha", type=str, default=None, help="Exact 40-char git HEAD SHA required")
    p_rg.add_argument(
        "--verification-contract",
        type=Path,
        default=None,
        help="Optional verification-contract.v1 JSON file to bind contract_id, surface_kind, and drive_command",
    )
    p_rg.add_argument(
        "--reference-time",
        type=str,
        default=None,
        help="Test-only RFC-3339 UTC clock override (requires SOC_ALLOW_CLOCK_OVERRIDE=1)",
    )
    p_rg.add_argument("--json", action="store_true")

    p_suite = sub.add_parser("suite", help="Run valid + adversarial fixture suite")
    p_suite.add_argument(
        "--fixtures",
        type=Path,
        default=REPO_ROOT / "tests" / "fixtures" / "soc",
    )
    p_suite.add_argument("--json", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "evaluate-policy":
        try:
            raw_req = sys.stdin.read() if args.request == "-" else Path(args.request).read_text(encoding="utf-8")
            untrusted_req = strict_json_loads(raw_req)
            if args.commit:
                if fcntl is None:
                    raise OSError("Atomic file locking (fcntl) is unavailable for --commit persistence.")
                if args.policy.is_symlink():
                    raise OSError(f"Refusing to commit state to symlinked policy file: {args.policy}")
                if not args.policy.is_file():
                    raise FileNotFoundError(f"Policy file does not exist: {args.policy}")
                lock_path = args.policy.parent / f".{args.policy.name}.lock"
                with lock_path.open("a+", encoding="utf-8") as lock_fh:
                    fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
                    try:
                        ref_clock = _resolve_cli_reference_time(args.reference_time, require_opt_in=True)
                        policy_doc = strict_json_loads(args.policy.read_text(encoding="utf-8"))
                        if not isinstance(policy_doc, dict):
                            raise ValueError("Policy JSON root must be an object.")
                        trusted_regs = copy.deepcopy(policy_doc)
                        trusted_regs.pop("evaluation_request", None)
                        decision = evaluate_separated_policy_request(
                            trusted_regs,
                            untrusted_req,
                            trusted_clock=ref_clock,
                            mutate_state_on_allow=True,
                        )
                        if decision.get("verdict") == "ALLOW" and decision.get("committed") is True:
                            try:
                                _persist_policy_state_atomic(args.policy, trusted_regs)
                            except OSError as persist_exc:
                                decision = {
                                    "verdict": "DENY",
                                    "reason_code": "COMMIT_PERSISTENCE_FAILED",
                                    "detail": f"Failed to persist committed policy state: {persist_exc}",
                                }
                    finally:
                        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
            else:
                ref_clock = _resolve_cli_reference_time(args.reference_time, require_opt_in=True)
                policy_doc = strict_json_loads(args.policy.read_text(encoding="utf-8"))
                if not isinstance(policy_doc, dict):
                    raise ValueError("Policy JSON root must be an object.")
                trusted_regs = copy.deepcopy(policy_doc)
                trusted_regs.pop("evaluation_request", None)
                decision = evaluate_separated_policy_request(
                    trusted_regs,
                    untrusted_req,
                    trusted_clock=ref_clock,
                    mutate_state_on_allow=False,
                )
        except _ClockOverrideNotAuthorized as exc:
            decision = {
                "verdict": "DENY",
                "reason_code": "CLOCK_OVERRIDE_NOT_AUTHORIZED",
                "detail": str(exc),
            }
        except (OSError, ValueError, TypeError, KeyError, RecursionError) as exc:
            decision = {
                "verdict": "DENY",
                "reason_code": "PARSE_OR_IO_ERROR",
                "detail": str(exc),
            }
        allowed = decision.get("verdict") == "ALLOW"
        if args.json:
            print(json.dumps({"ok": allowed, **decision}, indent=2, sort_keys=True))
        else:
            status = "ALLOW" if allowed else decision.get("verdict", "DENY")
            print(f"[{status}] reason={decision.get('reason_code')} detail={decision.get('detail', '')}")
        return 0 if allowed else 1

    if args.cmd == "verify-red-green-receipt":
        try:
            ref_clock = _resolve_cli_reference_time(args.reference_time, require_opt_in=True)
            raw_receipt = sys.stdin.read() if args.receipt == "-" else Path(args.receipt).read_text(encoding="utf-8")
            receipt_obj = strict_json_loads(raw_receipt)
            vfc_obj = None
            if args.verification_contract is not None:
                vfc_obj = strict_json_loads(args.verification_contract.read_text(encoding="utf-8"))
            res = validate_red_green_receipt(
                receipt_obj,
                expected_head_sha=args.expected_head_sha,
                verification_contract=vfc_obj,
                reference_time=ref_clock,
            )
        except _ClockOverrideNotAuthorized as exc:
            res = {
                "ok": False,
                "errors": [{"code": "CLOCK_OVERRIDE_NOT_AUTHORIZED", "message": str(exc)}],
            }
        except (OSError, ValueError, TypeError, KeyError, RecursionError) as exc:
            res = {
                "ok": False,
                "errors": [{"code": "PARSE_OR_IO_ERROR", "message": str(exc)}],
            }
        if args.json:
            print(json.dumps(res, indent=2, sort_keys=True))
        else:
            status = "PASS" if res["ok"] else "FAIL"
            print(f"[{status}] red-green-receipt head={res.get('exact_head_sha')}")
            for err in res["errors"]:
                print(f"  - {err['code']}: {err['message']}")
        return 0 if res["ok"] else 1

    if args.cmd == "validate":
        reg = SchemaRegistry()
        try:
            ref_clock = parse_rfc3339(args.reference_time) if args.reference_time else datetime.now(timezone.utc)
        except (ValueError, TypeError) as exc:
            print(json.dumps({"ok": False, "error": "INVALID_REFERENCE_TIME", "detail": str(exc)}))
            return 1
        gov_pol = None
        if args.governing_policy:
            try:
                gov_pol = strict_json_loads(args.governing_policy.read_text(encoding="utf-8"))
            except (OSError, ValueError, TypeError, RecursionError) as exc:
                print(json.dumps({"ok": False, "error": "INVALID_GOVERNING_POLICY", "detail": str(exc)}))
                return 1
            gp_check = validate_contract(
                gov_pol,
                registry=reg,
                reference_time=ref_clock,
                require_policy_allow=False,
            )
            if not gp_check["ok"]:
                print(json.dumps({"ok": False, "error": "INVALID_GOVERNING_POLICY", "details": gp_check["errors"]}))
                return 1
        p_store = None
        if args.prior_store:
            try:
                p_store = strict_json_loads(args.prior_store.read_text(encoding="utf-8"))
            except (OSError, ValueError, TypeError, RecursionError) as exc:
                print(json.dumps({"ok": False, "error": "INVALID_PRIOR_STORE", "detail": str(exc)}))
                return 1
        all_ok = True
        reports = {}
        for fpath in args.files:
            try:
                payload = strict_json_loads(fpath.read_text(encoding="utf-8"))
                res = validate_contract(
                    payload,
                    registry=reg,
                    reference_time=ref_clock,
                    governing_policy=gov_pol,
                    prior_verification_store=p_store,
                    require_policy_allow=not args.allow_policy_deny,
                )
            except (OSError, ValueError, TypeError, KeyError, RecursionError) as exc:
                err_code = "NON_FINITE_NUMBER" if "Non-finite" in str(exc) else "PARSE_ERROR"
                res = {"ok": False, "stage": "parse", "errors": [{"code": err_code, "message": str(exc)}]}
            reports[str(fpath)] = res
            if not res["ok"]:
                all_ok = False
        if args.json:
            print(json.dumps({"ok": all_ok, "reports": reports}, indent=2, sort_keys=True))
        else:
            for fname, rep in reports.items():
                status = "PASS" if rep["ok"] else "FAIL"
                verdict_str = ""
                if "policy_evaluation" in rep:
                    pe = rep["policy_evaluation"]
                    verdict_str = f" [policy_verdict={pe['verdict']} reason={pe['reason_code']}]"
                print(f"[{status}] {fname}{verdict_str}")
                for err in rep["errors"]:
                    print(f"  - {err['code']}: {err['message']}")
        return 0 if all_ok else 1

    suite_report = run_fixture_suite(args.fixtures)
    if args.json:
        print(json.dumps(suite_report, indent=2, sort_keys=True))
    else:
        print(
            f"SOC Contract & Adversarial Suite: {suite_report['passed']}/{suite_report['total']} passed "
            f"({suite_report['failed']} failed)"
        )
        for item in suite_report["results"]:
            mark = "PASS" if item["passed"] else "FAIL"
            if item["kind"] == "valid":
                print(f"  [{mark}] valid/{item['fixture']}")
            else:
                print(
                    f"  [{mark}] adversarial/{item['fixture']} -> expected={item['expected_rejection_code']} "
                    f"observed={item['observed_codes']}"
                )
    return 0 if suite_report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
