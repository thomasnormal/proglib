#!/usr/bin/env python3
"""Focused S2 check for parser-native VLA-bound identity and no-drop refusal."""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "extractors" / "c" / "extract.py"


def run_extract(source: str):
    with tempfile.TemporaryDirectory(prefix="c-s2-bound-") as directory:
        path = Path(directory) / "row.c"
        output = Path(directory) / "row.json"
        path.write_text(source, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, str(EXTRACT), str(path), "-o", str(output)],
            cwd=ROOT,
            env=os.environ.copy(),
            text=True,
            capture_output=True,
        )
        return result, json.loads(output.read_text()) if output.exists() else None


def walk(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)


def positive_identity_row():
    result, envelope = run_extract(
        "int f(int n) { int a[n + 1]; return sizeof a; }\n"
    )
    if result.returncode != 0:
        raise AssertionError(result.stderr)
    traits = [
        node for node in walk(envelope)
        if node.get("kind") == "UnaryExprOrTypeTraitExpr" and node.get("bound_expr")
    ]
    if len(traits) != 1:
        raise AssertionError("expected one parser-native VLA bound observation")
    bound = traits[0]["bound_expr"]
    nodes = list(walk(bound))
    if any(key in node for node in nodes for key in ("decl_offset", "ref_offset")):
        raise AssertionError("bound identity fell back to a source offset")
    parameter_ids = {
        node["decl_id"]
        for node in walk(envelope)
        if node.get("kind") == "ParmVarDecl" and isinstance(node.get("decl_id"), str)
    }
    referenced_ids = {
        node["decl_id"]
        for node in nodes
        if node.get("kind") == "DeclRefExpr" and isinstance(node.get("decl_id"), str)
    }
    if not referenced_ids or not referenced_ids <= parameter_ids:
        raise AssertionError("bound reference does not retain the parser declaration identity")
    if traits[0].get("bound_count") != 1:
        raise AssertionError("bound_count did not account for the parser VLA node")


def unsupported_bound_is_loud():
    result, envelope = run_extract(
        "int g(void); int f(void) { int a[g()]; return sizeof a; }\n"
    )
    if result.returncode == 0 or envelope is not None:
        raise AssertionError("unsupported bound node was silently accepted")
    if "C23 §6.7.6.2p2" not in result.stderr or "CallExpr" not in result.stderr:
        raise AssertionError("refusal did not name the parser node and clause")


def multiple_bounds_are_loud():
    result, envelope = run_extract(
        "int f(int n, int m) { int a[n][m]; return sizeof a; }\n"
    )
    if result.returncode == 0 or envelope is not None:
        raise AssertionError("nested VLA bounds were silently truncated")
    if "multiple-variable-array-bounds" not in result.stderr:
        raise AssertionError("nested VLA refusal did not name the dropped shape")


if __name__ == "__main__":
    positive_identity_row()
    unsupported_bound_is_loud()
    multiple_bounds_are_loud()
    print("C structured bound identity: PASS")
