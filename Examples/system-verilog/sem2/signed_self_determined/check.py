#!/usr/bin/env python3
"""Differential receipt for signed and unsigned self-determined comparisons."""

from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "signed_self_determined.sv"
ENVELOPE = HERE / "signed_self_determined.sv.json"
TB = HERE / "signed_self_determined_tb.sv"
EXPECTED = [
    ["a=10000000", "b=00000001", "u=10000000", "signed_lt=1", "unsigned_ge=1"],
    ["a=01111111", "b=10000000", "u=01111111", "signed_lt=0", "unsigned_ge=0"],
    ["a=11111111", "b=00000000", "u=11111111", "signed_lt=1", "unsigned_ge=1"],
    ["a=00000001", "b=11111111", "u=00000001", "signed_lt=0", "unsigned_ge=0"],
    ["a=x0000000", "b=00000001", "u=10000000", "signed_lt=x", "unsigned_ge=1"],
    ["a=00000001", "b=z0000000", "u=z0000000", "signed_lt=x", "unsigned_ge=x"],
    ["a=xxxxxxxx", "b=zzzzzzzz", "u=xxxxxxxx", "signed_lt=x", "unsigned_ge=x"],
    ["a=zzzzzzzz", "b=xxxxxxxx", "u=zzzzzzzz", "signed_lt=x", "unsigned_ge=x"],
]


def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    try:
        out, err = proc.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def simulator_rows(tool):
    with tempfile.TemporaryDirectory(prefix="sv-signed-self-determined-",
                                      dir=os.environ.get("TMPDIR", "/scratch")) as work:
        work = Path(work)
        if tool == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(TB)], work)
            return rows(run(["vvp", str(exe)], work))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb", str(SOURCE), str(TB)], work))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "signed_self_determined", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: signed/unsigned self-determined comparisons 8/8 rows MATCH")
    if not shutil.which("verilator"):
        raise RuntimeError("Verilator is required")
    run(["verilator", "--lint-only", "-Wall", "-GW=8", str(SOURCE)])
    print("Verilator 5.052: lint MATCH")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    actual = simulator_rows("iverilog")
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: {actual} != {EXPECTED}")
    print("Icarus Verilog 13.0: 8 rows MATCH")
    if shutil.which("xrun"):
        actual = simulator_rows("xrun")
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium: {actual} != {EXPECTED}")
        print("Xcelium 24.03-s004: 8 rows MATCH")
    else:
        print("Xcelium 24.03-s004: no result (binary unavailable)")


if __name__ == "__main__":
    main()
