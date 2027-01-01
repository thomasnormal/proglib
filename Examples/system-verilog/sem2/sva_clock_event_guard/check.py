#!/usr/bin/env python3
"""IEEE 1800-2023 §§9.4.2 and 16.16. Run from the repository root."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("extractors/sv").resolve()))
import extract

HERE = Path(__file__).resolve().parent
# Xcelium 24.03-s004. Sample times in ns, then outcomes in time order.
EVENTS = {
    "single": ([5, 35, 65, 75, 95, 105, 115], "1100111"),
    "vector": ([5, 25, 45, 65, 75, 95, 105, 115], "11000111"),
    "high": ([25, 105], "11"),
    "low": ([45, 115], "01"),
    "scalar": ([35, 105], "11"),
    "whole": ([45, 115], "01"),
}


def oracle(work):
    if not shutil.which("xrun"):
        print("No live Xcelium result.")
        return
    subprocess.run(["xrun", "-version"], check=True, timeout=30)
    sim = subprocess.run(
        ["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
         HERE / "events.sv", HERE / "tb.sv"], cwd=work, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
    lines = sim.stdout.splitlines()
    got = [s for s in lines if s.startswith("EVENT ")]
    want = [f"EVENT {name} {t} {outcome}" for name, (times, bits) in EVENTS.items()
            for t, outcome in zip(times, bits)]
    errors = [s for s in lines if "*F," in s or ("*E," in s and "*E,ASRTST" not in s)]
    if (sim.returncode not in (0, 1) or "DONE" not in lines or errors
            or sorted(want) != sorted(got)):
        raise SystemExit(sim.stdout)
    print(f"Xcelium matched {len(got)} assertion events")


def check(work):
    out = work / "events.json"
    extract.process_symbolic("events", [str(HERE / "events.sv")], [], str(out),
                             allow_errors=False)
    props = json.loads(out.read_text())["design"]["modules"][0]["properties"]
    if sorted(p["name"] for p in props) != sorted(EVENTS):
        raise SystemExit(props)
    for p in props:
        if p["name"] in ("scalar", "whole"):
            clock = "clk" if p["name"] == "scalar" else "bus"
            if p["clock"] != clock or p["ast"]["clock"] != clock or p["ast"]["edge"] != "posedge":
                raise SystemExit(p)
        elif "ast" in p:
            raise SystemExit(f"unrepresented event acquired an executable AST: {p}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
        oracle(Path(work))
