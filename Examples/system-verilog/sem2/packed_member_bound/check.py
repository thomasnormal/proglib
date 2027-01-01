#!/usr/bin/env python3
"""IEEE 1800-2023 §§7.4.1, 7.4.6, 11.5.1, 23.10, 26.3. Run from repository root."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("extractors/sv").resolve()))
import extract

HERE = Path(__file__).resolve().parent
# Xcelium 24.03-s004. Inputs a and en followed by the value for a valid
# index. Out-of-range member reads produce xxxx in the simulator.
ROWS = [
    ("0000", "0", "xxxx"),
    ("1010", "1", "1010"),
    ("0101", "0", "1010"),
    ("x0z1", "1", "x0z1"),
    ("x0z1", "x", "x0z1"),
    ("x0z1", "z", "x0z1"),
]
# Direct and nested packed fields use the module parameter. Both package
# types use the package's own constant N=2, even under a module override.
VALID = {
    "probe": (False, True, True),
    "agg36": (False, True, True),
    "pkgcase0": (True, True, True),
    "pkgcase12": (False, False, False),
    # Vary the width of a sibling field with a fixed array range, then
    # vary both. Exercise each spelling directly and through two aliases.
    "anon20": (True, True, True),
    "anon28": (True, True, True),
    "anon23": (False, True, True),
    "anon31": (False, True, True),
}


def oracle(work):
    if not shutil.which("xrun"):
        print("Using recorded Xcelium rows. Icarus 13 lacks unpacked struct support.")
        return
    subprocess.run(["xrun", "-version"], cwd=work, check=True)
    sources = [HERE / f"{top}.sv" for top in VALID]
    sim = subprocess.run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", *sources, HERE / "tb.sv"], cwd=work, text=True,
                         stdout=subprocess.PIPE, check=True, timeout=60)
    want = []
    for a, en, y in ROWS:
        values = [y if valid else "xxxx" for points in VALID.values() for valid in points]
        want.append(" ".join(["ROW", a, en, *values]))
    if [s for s in sim.stdout.splitlines() if s.startswith("ROW ")] != want:
        raise SystemExit(sim.stdout)
    print(f"Xcelium matched all {len(ROWS) * len(VALID) * 3} values")


def check(work):
    oracle(work)
    cases = work / "cases.json"
    plans, requests = [], []
    for top in VALID:
        envelope = str(work / f"{top}.sv.json")
        extract.process_symbolic(top, [str(HERE / f"{top}.sv")], [], envelope,
                                 allow_errors=False, retain_proc_rewrites=True)
        enable = "en" if top == "probe" else "idx"
        stimulus = [{"a": a, enable: en} for a, en, _ in ROWS]
        for n in (1, 2, 3):
            name = f"{top}_{n}"
            plans.append(dict(name=name, params={"N": n}, signals=["y"], stimulus=stimulus))
            requests.append(f"{envelope}\t{cases}\t{name}\tsrc\n")
    cases.write_text(json.dumps({"cases": plans}))
    run = subprocess.run(["lake", "env", "lean", "--run", "harness/sv/runner_ecanon.lean",
                          "--server"], input="".join(requests), text=True, capture_output=True,
                         check=True, timeout=120)
    records = [r for r in run.stderr.split("\n") if r.startswith("SVBATCH-RECORD ")]
    if len(records) != len(plans):
        raise SystemExit(run.stderr)
    for plan, record in zip(plans, records):
        name = plan["name"]
        top, _ = name.rsplit("_", 1)
        n = plan["params"]["N"]
        status, payload = record.split("\t", 1)
        got = [s for s in payload.split("\x1f") if s.startswith("CYCLE ")]
        if not VALID[top][n - 1]:
            # Invalid reads require the existing refusal until E can return xxxx.
            if (status != "SVBATCH-RECORD 1" or got or
                    "MemberAccessExpression:aggregate: path in 's' is invalid" not in payload):
                raise SystemExit(record)
            print(name, "invalid member refused")
        else:
            want = [f"CYCLE {i} y={y}" for i, (_, _, y) in enumerate(ROWS)]
            if status != "SVBATCH-RECORD 0" or got != want:
                raise SystemExit(record)
            print(name, "matched", len(got), "cycles")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        check(Path(td).resolve())
