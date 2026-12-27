#!/usr/bin/env python3
"""Reject SV records that silently turn an admitted value into a refusal.

The SV differential records are part of the harness contract.  When a row
that had no ``refusal`` in the base acquires one, the record must explain the
standard clause in ``refusal_clause`` or the row must already be tracked as a
known red with an owner.  This keeps a semantic regression from being hidden
by changing a value row into a refusal row.

Usage from the repository root::

    python3 tools/check_sv_refusal_transitions.py --base REV
    python3 tools/check_sv_refusal_transitions.py --self-test

``--base`` reads the base records with ``git show`` and the candidate records
from the worktree.  The checker is deliberately independent of a simulator.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from typing import Dict, Iterable, List, Mapping, Set


ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CASES_PATH = os.path.join("harness", "sv", "cases2.json")
KNOWN_RED_PATH = os.path.join("tools", "ci_known_red.tsv")


def _case_map(payload: object, source: str) -> Dict[str, Mapping[str, object]]:
    if not isinstance(payload, dict) or not isinstance(payload.get("cases"), list):
        raise ValueError("%s is not a cases2 object with a cases list" % source)
    result: Dict[str, Mapping[str, object]] = {}
    for index, row in enumerate(payload["cases"]):
        if not isinstance(row, dict) or not isinstance(row.get("name"), str):
            raise ValueError("%s case %d has no string name" % (source, index))
        name = row["name"]
        if name in result:
            raise ValueError("%s contains duplicate case %s" % (source, name))
        result[name] = row
    return result


def _has_refusal(row: Mapping[str, object]) -> bool:
    value = row.get("refusal")
    return isinstance(value, str) and bool(value.strip())


def _has_clause(row: Mapping[str, object]) -> bool:
    # Keep this field explicit.  A free-form ``measured`` note is evidence,
    # not a clause citation, and must not silently satisfy the gate.
    value = row.get("refusal_clause")
    return isinstance(value, str) and bool(value.strip())


def _known_red_items(path: str = KNOWN_RED_PATH) -> Set[str]:
    items: Set[str] = set()
    with open(os.path.join(ROOT, path), encoding="utf-8") as source:
        for line_number, line in enumerate(source, 1):
            text = line.rstrip("\n")
            if not text or text.startswith("#") or text.startswith("phase\t"):
                continue
            fields = text.split("\t")
            if len(fields) < 3 or not fields[1] or not fields[2].strip():
                raise ValueError(
                    "%s:%d is not a phase/item/owner row" % (path, line_number)
                )
            items.add(fields[1])
    return items


def _transitions(
    old: Mapping[str, Mapping[str, object]],
    new: Mapping[str, Mapping[str, object]],
    known_red: Iterable[str],
) -> List[str]:
    known = set(known_red)
    errors: List[str] = []
    # A value row is identified by its name.  If that name disappears, a
    # records edit has hidden the old observation even when a replacement row
    # with a different name was added.  Keep the comparison name-based and
    # require an explicit owner entry for an intentional rename.
    for name in sorted(set(old) - set(new)):
        before = old[name]
        if _has_refusal(before) or name in known:
            continue
        errors.append(
            "%s: value row disappeared; keep the same name or add an explicit "
            "owner entry in %s for an intentional rename" % (name, KNOWN_RED_PATH)
        )
    for name in sorted(set(old) & set(new)):
        before, after = old[name], new[name]
        if _has_refusal(before) or not _has_refusal(after):
            continue
        if _has_clause(after):
            continue
        if name in known:
            continue
        errors.append(
            "%s: value -> refusal %r without refusal_clause or an owner in %s"
            % (name, after.get("refusal"), KNOWN_RED_PATH)
        )
    return errors


def _load_revision(revision: str) -> Mapping[str, object]:
    try:
        raw = subprocess.check_output(
            ["git", "show", "%s:%s" % (revision, CASES_PATH)],
            cwd=ROOT,
            stderr=subprocess.STDOUT,
        )
    except subprocess.CalledProcessError as error:
        detail = error.output.decode("utf-8", "replace").strip()
        raise ValueError("cannot read %s:%s%s" %
                         (revision, CASES_PATH, ": " + detail if detail else ""))
    try:
        return json.loads(raw.decode("utf-8"))
    except json.JSONDecodeError as error:
        raise ValueError("%s:%s is not valid JSON: %s" %
                         (revision, CASES_PATH, error))


def _load_worktree() -> Mapping[str, object]:
    with open(os.path.join(ROOT, CASES_PATH), encoding="utf-8") as source:
        return json.load(source)


def check_revision(revision: str) -> List[str]:
    old = _case_map(_load_revision(revision), "%s:%s" % (revision, CASES_PATH))
    new = _case_map(_load_worktree(), CASES_PATH)
    return _transitions(old, new, _known_red_items())


def _self_test() -> None:
    def row(name: str, **extra: object) -> Mapping[str, object]:
        value: Dict[str, object] = {"name": name, "signals": []}
        value.update(extra)
        return value

    old = {"clause": row("clause"), "owned": row("owned"),
           "bad": row("bad"), "empty_clause": row("empty_clause"),
           "deleted": row("deleted"), "renamed": row("renamed"),
           "unchanged": row("unchanged", refusal="old refusal")}
    new = {
        "clause": row("clause", refusal="AssignmentExpression:target",
                       refusal_clause="IEEE 1800-2023 §10.4.1"),
        "owned": row("owned", refusal="Schedule:preemptive"),
        "bad": row("bad", refusal="ProceduralBlockSymbol:Always"),
        "empty_clause": row("empty_clause", refusal="unsupported",
                             refusal_clause=" "),
        "replacement": row("replacement"),
        "unchanged": row("unchanged", refusal="new refusal"),
    }
    errors = _transitions(old, new, {"owned"})
    assert {error.split(":", 1)[0] for error in errors} == {
        "bad", "deleted", "empty_clause", "renamed"
    }, errors
    owned_errors = _transitions(
        old, new, {"owned", "deleted", "renamed"}
    )
    assert {error.split(":", 1)[0] for error in owned_errors} == {
        "bad", "empty_clause"
    }, owned_errors
    assert not _transitions(
        {"clause": old["clause"]}, {"clause": new["clause"]}, set()
    )
    assert _transitions({"empty_clause": old["clause"]},
                        {"empty_clause": new["empty_clause"]}, set())
    print("sv refusal-transition self-test: PASS")


def main(argv: List[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--base", metavar="REV", help="base revision to compare")
    group.add_argument("--self-test", action="store_true", help="run synthetic transition tests")
    args = parser.parse_args(argv)
    try:
        # The CI driver always supplies --base.  On a full run its value is
        # empty, so exercise the synthetic cases only.  On a changed run,
        # exercise those cases first and then compare the records to the base.
        _self_test()
        if args.self_test or not args.base:
            return 0
        errors = check_revision(args.base)
    except (OSError, ValueError, json.JSONDecodeError) as error:
        print("sv refusal-transition gate: ERROR: %s" % error, file=sys.stderr)
        return 2
    if errors:
        print("sv refusal-transition gate: FAIL (%d unowned value -> refusal rows)" %
              len(errors), file=sys.stderr)
        for error in errors:
            print("  " + error, file=sys.stderr)
        return 1
    print("sv refusal-transition gate: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
