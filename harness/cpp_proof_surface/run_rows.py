#!/usr/bin/env python3
"""Run the source-derived C++ proof-surface rows through the pinned front door."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
ROW_DIR = Path(__file__).resolve().parent
ROWS = [
    "while_break.cpp",
    "for_init_scope.cpp",
    "short_circuit_side_effects.cpp",
    "class_by_value_copy_move.cpp",
    "destructor_scope_exits.cpp",
]

def run(row):
    cache = Path(os.environ["TMPDIR"]) / "cpp-proof-surface-cache"
    cache.mkdir(parents=True, exist_ok=True)
    source = ROW_DIR / row
    result = subprocess.run(
        ["python3", str(ROOT / "tools/leanc"), "--lang", "c++", "--compare",
         "--fuel", "20000", "--cache", str(cache), "--json", str(source)],
        cwd=ROOT, text=True, capture_output=True, timeout=300,
    )
    payload = None
    if result.stdout.strip():
        try:
            payload = json.loads(result.stdout)
        except json.JSONDecodeError:
            payload = None
    if payload is not None:
        verdict = payload.get("verdict", "ORACLE")
        detail = payload.get("evidence", {}).get("model", {}).get("detail", "")
        compiler = payload.get("compiler", "")
        native = payload.get("evidence", {}).get("native", {})
        sanitizer = payload.get("evidence", {}).get("sanitizer", {})
    else:
        verdict = "REFUSE" if result.returncode == 2 else "ORACLE"
        detail = (result.stderr or result.stdout).strip()
        compiler = ""
        native = {}
        sanitizer = {}
    return {
        "id": source.stem,
        "source": row,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "verdict": verdict,
        "detail": detail,
        "compiler": compiler,
        "native": native,
        "sanitizer": sanitizer,
        "exit_code": result.returncode,
    }

def main():
    rows = [run(row) for row in ROWS]
    output = ROW_DIR / "rows.json"
    output.write_text(json.dumps({"format": "cpp-proof-surface-rows-1", "rows": rows}, indent=2, sort_keys=True) + "\n")
    matches = sum(row["verdict"] == "MATCH" for row in rows)
    refusals = sum(row["verdict"] == "REFUSE" for row in rows)
    digest = hashlib.sha256(output.read_bytes()).hexdigest()
    print(f"CPP-PROOF-SURFACE ROWS {len(rows)} match={matches} refuse={refusals} {digest}")
    return 0 if matches + refusals == len(rows) else 1

if __name__ == "__main__":
    raise SystemExit(main())
