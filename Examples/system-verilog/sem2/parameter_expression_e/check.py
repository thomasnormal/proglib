#!/usr/bin/env python3
"""Check the accepted package parameter-expression boundary."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "harness/sv"))
from xcelium_probe import probe_xcelium

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "parameter_expression_e.sv"
ENVELOPE = HERE / "parameter_expression_e.sv.json"


def run(args, cwd=ROOT, check=True):
    result = subprocess.run(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    result = []
    for line in output.splitlines():
        if not line.startswith("ROW "):
            continue
        fields = line.split()[2:]
        result.append([field.split("=", 1)[1] for field in fields])
    return result


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as temporary:
        run(["python3", "extractors/sv/extract.py", "--top",
             "parameter_expression_e", "-o", temporary.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(temporary.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")

    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: parameter expression accepted")

    expected = [
        ["0", "0", "xxxxxx"], ["1", "0", "000000"],
        ["0", "1", "000000"], ["1", "1", "000000"],
        ["0", "x", "000000"], ["1", "x", "000000"],
        ["0", "z", "000000"], ["1", "z", "000000"],
    ]
    sources = [str(SOURCE), str(HERE / "parameter_expression_e_tb.sv")]
    if shutil.which("iverilog"):
        with tempfile.TemporaryDirectory(prefix="sv-parameter-expression-") as work:
            executable = str(Path(work) / "sim")
            run(["iverilog", "-g2012", "-s", "parameter_expression_e_tb",
                 "-o", executable] + sources, work)
            output = run(["vvp", executable], work).stdout
        if rows(output) != expected:
            raise RuntimeError(f"Icarus rows {rows(output)} != {expected}")
        print("Icarus Verilog 13.0: 8 source rows MATCH")
    else:
        print("no Icarus result: iverilog unavailable")

    if shutil.which("xrun"):
        status, details = probe_xcelium()
        print(details)
        if status == 0:
            with tempfile.TemporaryDirectory(prefix="sv-parameter-expression-xrun-") as work:
                result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                              "-top", "parameter_expression_e_tb"] + sources,
                             work, check=False)
            if rows(result.stdout) != expected:
                raise RuntimeError(f"Xcelium rows {rows(result.stdout)} != {expected}")
            print("Xcelium 24.03-s004: 8 source rows MATCH")
        elif status == 77:
            print("no Xcelium result: explicit license refusal")
        else:
            raise RuntimeError("Xcelium readiness probe failed")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
