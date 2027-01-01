#!/usr/bin/env python3
"""IEEE 1800-2023 §§9.4.2, 16.12 and 16.15. Run from the repository root."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("extractors/sv").resolve()))
import extract

HERE = Path(__file__).resolve().parent
# Xcelium 24.03-s004. Time of every failing attempt in the ten-edge trace.
FAILURES = {
    "disable": [15, 45, 55, 85, 95],
    "nested": [15, 45, 55, 85, 95],
    "iff": [15, 45, 55],
    "override": [5, 15, 45, 55, 85, 95],
}


def oracle(work):
    if not shutil.which("xrun"):
        print("No live simulator result. Icarus 13 lacks concurrent assertion support.")
        return
    subprocess.run(["xrun", "-version"], cwd=work, check=True)
    sim = subprocess.run(
        ["xrun", "-sv", "-timescale", "1ns/1ps", "-top", "tb",
         HERE / "guarded.sv", HERE / "tb.sv"], cwd=work, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    # Expected assertion failures give xrun a nonzero exit code.
    lines = sim.stdout.splitlines()
    want = [f"FAIL {p} {t}" for p, times in FAILURES.items() for t in times]
    got = [line for line in lines if line.startswith("FAIL ")]
    errors = [line for line in lines if "*F," in line or
              ("*E," in line and "*E,ASRTST" not in line)]
    if (sim.returncode not in (0, 1) or "DONE" not in lines or errors
            or sorted(want) != sorted(got)):
        raise SystemExit(sim.stdout)
    print("Xcelium matched the failures of all four properties across ten edges")


def check(work):
    out = work / "guarded.sv.json"
    extract.process_symbolic("guarded", [str(HERE / "guarded.sv")], [], str(out))
    properties = json.loads(out.read_text())["design"]["modules"][0]["properties"]
    if sorted(p["name"] for p in properties) != sorted("p_" + p for p in FAILURES):
        raise SystemExit(properties)
    for prop in properties:
        if prop["clock"] != "clk" or prop["property_kind"] != "assert":
            raise SystemExit(prop)
        if prop["name"] == "p_override":
            if prop["ast"]["property"]["kind"] != "SvaDisable":
                raise SystemExit(prop)
        elif "ast" in prop:
            raise SystemExit(f"unrepresented guard disappeared from {prop}")
    print("Three guarded properties retained without an executable AST, explicit override retained")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        oracle(Path(td))
        check(Path(td))
