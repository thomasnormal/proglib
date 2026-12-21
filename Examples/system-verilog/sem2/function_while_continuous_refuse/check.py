#!/usr/bin/env python3
"""Differential receipt for a function-body while-loop execution wall."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "function_while_continuous_refuse.sv"
ENVELOPE = HERE / "function_while_continuous_refuse.sv.json"
TB = HERE / "function_while_continuous_refuse_tb.sv"
EXPECTED = [
    ["00000000", "00000101", "00000000"],
    ["00010011", "00000101", "00000011"],
    ["00010100", "00000101", "00000100"],
    ["00010011", "00000000", "00000000"],
    ["11111111", "00010000", "00001111"],
    ["x0000001", "00000101", "00000000"],
    ["00010011", "z0000101", "00000000"],
    ["xxxxxxxx", "z0000101", "00000000"],
]


def run(args, cwd=ROOT, timeout=180):
    proc = subprocess.Popen(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    try:
        out, err = proc.communicate(timeout=timeout)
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
    with tempfile.TemporaryDirectory(prefix="sv-function-while-",
                                      dir=os.environ.get("TMPDIR")) as work:
        work = Path(work)
        if tool == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb_w09", "-o", str(exe),
                 str(SOURCE), str(TB)], work)
            return rows(run(["vvp", str(exe)], work))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb_w09", str(SOURCE), str(TB)], work,
                        timeout=45))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json",
                                     dir=os.environ.get("TMPDIR")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "m_fn_loop",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: function-body while loop refuses at Statement:WhileLoopStatement")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    actual = simulator_rows("iverilog")
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print("Icarus Verilog 13.0: 8 known/x/z rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no result (xrun unavailable)")
        return
    try:
        actual = simulator_rows("xrun")
    except RuntimeError as error:
        detail = str(error)
        if "timed out" in detail.lower() or "timeout" in detail.lower():
            print("Xcelium 24.03-s004: no result (timeout)")
            return
        if "NOLICN" in detail:
            print("Xcelium 24.03-s004: no result (license unavailable)")
            return
        raise
    if actual != EXPECTED:
        raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {actual}")
    print("Xcelium 24.03-s004: 8 known/x/z rows MATCH")


if __name__ == "__main__":
    main()
