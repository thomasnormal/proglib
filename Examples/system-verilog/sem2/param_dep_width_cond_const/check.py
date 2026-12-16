#!/usr/bin/env python3
"""Differential receipt for a conditional parameter-width constant cast."""

from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "param_dep_width_cond_const.sv"
ENVELOPE = HERE / "param_dep_width_cond_const.sv.json"
TB = HERE / "param_dep_width_cond_const_tb.sv"
EXPECTED = [
    ["d1", "0"],
    ["d2", "10"],
    ["d3", "101"],
    ["d4", "x011"],
    ["d8", "z0101010"],
    ["d16", "0001001000110100"],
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
    answer = []
    for line in output.splitlines():
        if line.startswith("ROW "):
            fields = line.split()
            answer.append([fields[1], fields[2].split("=", 1)[1]])
    return answer


def source_rows(tool):
    with tempfile.TemporaryDirectory(prefix="sv-param-cond-",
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
             "param_dep_width_cond_const", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: conditional parameter-width constant cast 6/6 rows MATCH")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    actual = source_rows("iverilog")
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print("Icarus Verilog 13.0: 6 rows MATCH")
    if shutil.which("xrun"):
        actual = source_rows("xrun")
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {actual}")
        print("Xcelium 24.03-s004: 6 rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
