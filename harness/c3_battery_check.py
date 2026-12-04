#!/usr/bin/env python3
"""Validate the source-derived GCC C23 run battery without reading source text."""

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "harness" / "c3_battery.json"


def main():
    data = json.loads(MANIFEST.read_text())
    rows = data.get("rows", [])
    if len(rows) != 76:
        raise SystemExit("C3 battery must contain all 76 gcc c23-run rows")
    ids = set()
    for row in rows:
        required = {"id", "source", "source_sha256", "clause", "oracle",
                    "standard", "baseline"}
        missing = required - set(row)
        if missing:
            raise SystemExit(row.get("id", "<unknown>") + ": missing " +
                             ", ".join(sorted(missing)))
        if row["id"] in ids:
            raise SystemExit("duplicate row " + row["id"])
        ids.add(row["id"])
        if row["oracle"].get("status") != "no result claimed":
            raise SystemExit(row["id"] + ": oracle status must be explicit")
        if len(row["source_sha256"]) != 64:
            raise SystemExit(row["id"] + ": invalid source hash")
    print("C3 battery check: 76 source-derived rows, hashes and no-oracle fields present")


if __name__ == "__main__":
    main()
