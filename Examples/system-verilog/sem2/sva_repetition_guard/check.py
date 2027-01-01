#!/usr/bin/env python3
"""IEEE 1800-2023 §16.9.2. Run from the repository root."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("extractors/sv").resolve()))
import extract

HERE = Path(__file__).resolve().parent
# Xcelium 24.03-s004. Failing attempts in nanoseconds.
FAILURES = {
    "twice": [65, 105],
    "go": [25, 55, 65, 95, 105],
    "spaced": [25, 45, 55, 65, 95, 105],
    "consequent": [5, 25, 45, 55, 65, 95, 105],
    "once": [5, 25, 55, 65, 95, 105],
}


def oracle(work):
    if not shutil.which("xrun"):
        print("No live oracle result. Icarus 13 lacks concurrent assertion support.")
        return
    subprocess.run(["xrun", "-version"], cwd=work, check=True)
    for mode, end in [("SHORT", 15), ("FULL", 115)]:
        sim = subprocess.run(
            ["xrun", "-sv", "-timescale", "1ns/1ps", "-top", "tb",
             HERE / "repeated.sv", HERE / "tb.sv", "+" + mode], cwd=work, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
        lines = sim.stdout.splitlines()
        want = [f"FAIL {p} {t}" for p, times in FAILURES.items() for t in times if t <= end]
        got = [line for line in lines if line.startswith("FAIL ")]
        errors = [line for line in lines if "*F," in line or
                  ("*E," in line and "*E,ASRTST" not in line)]
        if (sim.returncode not in (0, 1) or "DONE" not in lines or errors
                or sorted(want) != sorted(got)):
            raise SystemExit(sim.stdout)
        print(mode, "Xcelium matched all five assertion traces")


def check(work):
    out = work / "repeated.sv.json"
    extract.process_symbolic("repeated", [str(HERE / "repeated.sv")], [], str(out))
    properties = json.loads(out.read_text())["design"]["modules"][0]["properties"]
    if sorted(p["name"] for p in properties) != sorted(FAILURES):
        raise SystemExit(properties)
    for prop in properties:
        if prop["clock"] != "clk" or prop["property_kind"] != "assert":
            raise SystemExit(prop)
        if prop["name"] == "once":
            if prop["ast"]["property"]["kind"] != "SvaImplication":
                raise SystemExit(prop)
        elif "ast" in prop:
            raise SystemExit(f"repetition lost in {prop['name']}")
    print("Four repetitions retained without executable AST, plain implication preserved")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        check(Path(td))
        oracle(Path(td))
