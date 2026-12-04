#!/usr/bin/env python3
"""Validate the source-derived public C++ wall battery."""

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "harness" / "cpp_walls_public.json"

EXPECTED_ROWS = {
    "cpp-wall-object-member": 6,
    "cpp-wall-nonintegral-signature": 5,
    "cpp-wall-attributes": 2,
    "cpp-wall-static-storage": 1,
    "cpp-wall-implicit-constructors": 3,
    "cpp-wall-main-reference": 1,
}


def main():
    data = json.loads(MANIFEST.read_text())
    source = data.get("source", {})
    if source.get("frontend") != "Clang/LLVM 21.1.8":
        raise SystemExit("C++ wall battery must use the pinned Clang frontend")
    if source.get("language") != "C++23":
        raise SystemExit("C++ wall battery must use the C++23 profile")
    if source.get("translation_units") != 1 or source.get("source_bodies") != 14:
        raise SystemExit("C++ wall source denominator changed")
    if len(source.get("source_sha256", "")) != 64:
        raise SystemExit("C++ wall source hash is missing or malformed")

    rows = data.get("rows", [])
    if {row.get("id") for row in rows} != set(EXPECTED_ROWS):
        raise SystemExit("C++ wall rows do not match the registered refusal families")
    for row in rows:
        row_id = row["id"]
        if row.get("count") != EXPECTED_ROWS[row_id]:
            raise SystemExit(row_id + ": source-derived count changed")
        if not row.get("first_refusal") or not row.get("clang_nodes"):
            raise SystemExit(row_id + ": refusal family or Clang node evidence is missing")

    runtime = data.get("runtime", {})
    if runtime != {
        "loaded": 0,
        "total": 1,
        "verdict": "no C++ runner admitted",
        "oracle_result_claimed": False,
    }:
        raise SystemExit("C++ wall runtime boundary changed")
    print("C++ wall battery check: 6 source-derived families, 14 source bodies, no oracle claim")


if __name__ == "__main__":
    main()
