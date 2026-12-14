#!/usr/bin/env python3
"""Differential receipt for packed select targets in an initial block."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [["index_y=x", "range_y=01"]]


def run(args, cwd=ROOT, timeout=240):
    proc = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, start_new_session=True)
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


def testbench():
    return '''`timescale 1ns/1ps
module initial_packed_select_e_tb;
  wire index_y; wire [1:0] range_y;
  initial_packed_select_e dut(.index_y(index_y), .range_y(range_y));
  initial begin
    #1 $display("ROW index_y=%b range_y=%b", index_y, range_y);
    $finish;
  end
endmodule
'''


def main():
    generated = HERE / "initial_packed_select_e.sv.json"
    with tempfile.NamedTemporaryFile(suffix=".json") as temp:
        run(["python3", "extractors/sv/extract.py", "--top",
             "initial_packed_select_e", "--retain-proc-rewrites",
             "-o", temp.name,
             str((HERE / "initial_packed_select_e.sv").relative_to(ROOT))])
        if Path(temp.name).read_bytes() != generated.read_bytes():
            raise RuntimeError("extractor envelope is not reproducible")
    print("extractor: packed-select initial envelope regenerates byte-identically")

    run(["lake", "build",
         "Examples.«system-verilog».sem2.initial_packed_select_e.agree"])
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: index and range initial-target rows MATCH")

    source = str(HERE / "initial_packed_select_e.sv")
    simulators = ["iverilog"] + (["xrun"] if shutil.which("xrun") else [])
    for simulator in simulators:
        with tempfile.TemporaryDirectory(prefix="sv-initial-packed-select-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(testbench())
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "initial_packed_select_e_tb",
                     "-o", str(exe), source, str(tb)], work)
                actual = rows(run(["vvp", str(exe)], work))
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "initial_packed_select_e_tb", source,
                                   str(tb)], work))
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual!r} != {EXPECTED!r}")
        version = run(["iverilog", "-V"] if simulator == "iverilog"
                      else ["xrun", "-version"]).splitlines()[0]
        print(f"{version}: 1 row MATCH")


if __name__ == "__main__":
    main()
