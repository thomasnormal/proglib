"""Cross-check packed typedef bounds at two parameter points.

Run from the repository root after building the canonical E runner imports.
XRUN can name a wrapper for the reference simulator.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
XRUN = os.environ.get("XRUN", "xrun")


def run(argv, cwd, stdin=None):
    result = subprocess.run(argv, cwd=cwd, input=stdin, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout)
    return result.stdout


def simulations(top, work):
    sources = [HERE / f"{top}.sv", HERE / f"{top}_tb.sv"]
    testbench = top + "_tb"
    iverilog = run(["iverilog", "-V"], work).splitlines()[0]
    xcelium = run([XRUN, "-version"], work).splitlines()[0]
    run(["iverilog", "-g2012", "-s", testbench, "-o", "sim", *sources], work)
    iv = run(["vvp", "sim"], work)
    xc = run([XRUN, "-sv", "-q", "-timescale", "1ns/1ps",
              "-top", testbench, *sources], work)

    def rows(output):
        return [s.split() for s in output.splitlines() if s.startswith("ROW ")]

    result = rows(iv)
    if len(result) != 8 or result != rows(xc):
        raise SystemExit(f"{top} simulator disagreement or missing rows\n{iv}\n{xc}")
    for row in result:
        print(top, iverilog, xcelium, *row)
    return result


def main():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        commands = []
        checks = []
        for top, extra in (("qualified", 1), ("vector", 0)):
            rows = simulations(top, work)
            envelope = work / f"{top}.sv.json"
            run([sys.executable, "extractors/sv/extract.py", "--top", top,
                 "-o", envelope, HERE / f"{top}.sv"], Path.cwd())
            cases = []
            path = work / f"{top}.case.json"
            for n in (2, 3):
                label = f"{top}-{n}"
                width = 2 * n + extra
                cases.append(dict(name=label, params={"N": n}, signals=["y"],
                                  stimulus=[{"a": row[1][-width:]} for row in rows]))
                commands.append(f"{envelope}\t{path}\t{label}\tsrc\n")
                checks.append((label, [row[n] for row in rows]))
            path.write_text(json.dumps({"cases": cases}))

        output = run(["lake", "env", "lean", "--run", "harness/sv/runner_ecanon.lean",
                      "--server"], Path.cwd(), "".join(commands))
        records = [s for s in output.split("\n") if s.startswith("SVBATCH-RECORD ")]
        if len(records) != len(checks):
            raise SystemExit(output)
        for (label, expected), record in zip(checks, records):
            if label.startswith("qualified-"):
                if not (record.startswith("SVBATCH-RECORD 1\tERROR: instantiateE2:")
                        and "VariableSymbol:default-point-aggregate" in record
                        and "(data)" in record):
                    raise SystemExit(f"{label} missing aggregate refusal: {record}")
                print(label, "refused parameter-dependent packed aggregate")
            else:
                actual = [field.split(" y=")[-1] for field in record.split("\x1f")
                          if field.startswith("CYCLE ")]
                if not record.startswith("SVBATCH-RECORD 0\t") or actual != expected:
                    raise SystemExit(f"{label}: expected {expected}, got {record}")
                print(label, "MATCH", len(actual))


if __name__ == "__main__":
    main()
