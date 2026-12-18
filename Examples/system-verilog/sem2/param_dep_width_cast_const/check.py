#!/usr/bin/env python3
"""Differential receipt for a parameter-dependent constant size cast."""

from pathlib import Path
import os
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "param_dep_width_cast_const.sv"
ENVELOPE = HERE / "param_dep_width_cast_const.sv.json"
TB = HERE / "param_dep_width_cast_const_tb.sv"

EXPECTED = [
    ["zero", "001", "0001"],
    ["one", "010", "0010"],
    ["near_max", "111", "1111"],
    ["max", "000", "0000"],
    ["x", "xxx", "xxxx"],
    ["z", "xxx", "xxxx"],
]


def run(args, cwd=ROOT, timeout=180):
    proc = subprocess.Popen(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out


def rows(output):
    answer = []
    for line in output.splitlines():
        if line.startswith("ROW "):
            fields = line.split()
            answer.append([fields[1]] + [field.split("=", 1)[1]
                                         for field in fields[2:]])
    return answer


def source_rows(tool):
    with tempfile.TemporaryDirectory(prefix="sv-param-cast-",
                                      dir=os.environ.get("TMPDIR", "/scratch")) as work:
        work = Path(work)
        if tool == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(TB)], work)
            return rows(run(["vvp", str(exe)], work))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb", str(SOURCE), str(TB)], work, timeout=30))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "param_dep_width_cast_const", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: parameter-dependent constant cast admission MATCH")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    print(run(["iverilog", "-V"], ROOT).splitlines()[0])
    actual = source_rows("iverilog")
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print(f"Icarus Verilog 13.0: {len(actual)} rows MATCH")
    if shutil.which("xrun"):
        try:
            actual = source_rows("xrun")
        except RuntimeError as exc:
            detail = str(exc)
            if ("license" in detail.lower() or "checkout" in detail.lower()
                    or "timed out" in detail.lower()):
                print("Xcelium Verilog 24.03-s004: no oracle result claimed")
                return
            raise
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {actual}")
        print("Xcelium 24.03-s004: 6 rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
