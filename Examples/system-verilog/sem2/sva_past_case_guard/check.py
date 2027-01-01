#!/usr/bin/env python3
"""IEEE 1800-2023 §§11.4.5, 16.9.3. Run from the repository root."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("extractors/sv").resolve()))
import extract

HERE = Path(__file__).resolve().parent
# Xcelium 24.03-s004. On x/x and z/z only logical equality fails.
FAILURES = {
    "logical_eq": [15, 35, 55, 115],
    "case_left": [55, 115],
    "case_right": [55, 115],
    "case_both": [55, 115],
    "case_current": [55, 115],
}


def oracle(work):
    if not shutil.which("xrun"):
        print("No live Xcelium result. Icarus 13 lacks concurrent assertions.")
        return
    subprocess.run(["xrun", "-version"], cwd=work, check=True)
    for mode, end in [("SHORT", 15), ("FULL", 115)]:
        sim = subprocess.run(
            ["xrun", "-sv", "-timescale", "1ns/1ps", "-top", "tb",
             HERE / "past_eq.sv", HERE / "tb.sv", "+" + mode], cwd=work, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
        lines = sim.stdout.splitlines()
        want = [f"FAIL {p} {t}" for p, times in FAILURES.items() for t in times if t <= end]
        got = [line for line in lines if line.startswith("FAIL ")]
        errors = [line for line in lines if "*F," in line or
                  ("*E," in line and "*E,ASRTST" not in line)]
        if (sim.returncode not in (0, 1) or "DONE" not in lines or errors
                or sorted(want) != sorted(got)):
            raise SystemExit(sim.stdout)
        print(mode, "Xcelium matched all five assertions")


def check(work):
    out = work / "past_eq.sv.json"
    extract.process_symbolic("past_eq", [str(HERE / "past_eq.sv")], [], str(out))
    properties = json.loads(out.read_text())["design"]["modules"][0]["properties"]
    if sorted(p["name"] for p in properties) != sorted(FAILURES):
        raise SystemExit(properties)
    for prop in properties:
        if prop["clock"] != "clk" or prop["property_kind"] != "assert":
            raise SystemExit(prop)
        if prop["name"] in ("case_left", "case_right", "case_both"):
            if "ast" in prop:
                raise SystemExit(f"sampled case equality lost in {prop['name']}")
            continue
        test = prop["ast"]["property"]["consequent"]["test"]
        if prop["name"] == "logical_eq":
            if test["kind"] != "SvaValueEq" or test["left"]["kind"] != "SvaPastValue":
                raise SystemExit(prop)
        elif test["kind"] != "SvaExpr" or test["expr"]["op"] != "===":
            raise SystemExit(prop)
    print("Sampled case equality withheld, other operators preserved")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        check(Path(td))
        oracle(Path(td))
