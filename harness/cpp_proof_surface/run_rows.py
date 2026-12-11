#!/usr/bin/env python3
"""Run the source-derived C++ proof-surface rows through the pinned front door."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[2]
ROW_DIR = Path(__file__).resolve().parent
ROWS = [
    "while_break.cpp",
    "while_continue.cpp",
    "while_return.cpp",
    "for_init_scope.cpp",
    "for_break_scope.cpp",
    "short_circuit_side_effects.cpp",
    "short_circuit_or_side_effects.cpp",
    "class_by_value_copy_move.cpp",
    "destructor_scope_exits.cpp",
]

def run(row):
    cache = Path(os.environ.get("TMPDIR", "/tmp")) / "cpp-proof-surface-cache"
    cache.mkdir(parents=True, exist_ok=True)
    source = ROW_DIR / row
    result = subprocess.run(
        ["python3", str(ROOT / "tools/leanc"), "--lang", "c++", "--compare",
         "--fuel", "200000", "--cache", str(cache), "--json", str(source)],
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

def ensure_runner():
    """Build once so row timeouts measure execution, not Lean compilation."""
    subprocess.run(["lake", "build", "c-torture-run"], cwd=ROOT, check=True)

def main():
    origin_master = subprocess.run(
        ["git", "rev-parse", "origin/master"], cwd=ROOT, check=True,
        text=True, capture_output=True,
    ).stdout.strip()
    ensure_runner()
    rows = [run(row) for row in ROWS]
    output = ROW_DIR / "rows.json"
    payload = {
        "format": "cpp-proof-surface-rows-1",
        "origin_master": origin_master,
        "run_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "rows": rows,
    }
    output.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    matches = sum(row["verdict"] == "MATCH" for row in rows)
    refusals = sum(row["verdict"] == "REFUSE" for row in rows)
    digest = hashlib.sha256(output.read_bytes()).hexdigest()
    print(f"CPP-PROOF-SURFACE ROWS {len(rows)} match={matches} refuse={refusals} {digest}")
    return 0 if matches + refusals == len(rows) else 1

if __name__ == "__main__":
    raise SystemExit(main())
