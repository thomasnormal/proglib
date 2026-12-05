#!/usr/bin/env python3
"""Differential receipt for the canonical-E function-return containment."""
from pathlib import Path
import os
import signal
import shutil
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "harness/sv"))
from xcelium_probe import probe_xcelium


def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}\n{out}{err}")
    return out


def rows(output):
    return [line.split("=", 1)[1] for line in output.splitlines()
            if line.startswith("ROW ")]


def testbench():
    return '''module w5_tb;
  logic [7:0] a;
  wire [31:0] y;
  w5_function_return dut(.a(a), .y(y));
  initial begin
    a = 8'hb5; #1 $display("ROW y=%h", y);
    a = 8'h65; #1 $display("ROW y=%h", y);
    a = 8'hxx; #1 $display("ROW y=%h", y);
    a = 8'hzz; #1 $display("ROW y=%h", y);
    $finish;
  end
endmodule
'''


def simulate(sim):
    with tempfile.TemporaryDirectory(prefix="sv-w5-function-return-") as td:
        td = Path(td)
        tb = td / "tb.sv"
        tb.write_text(testbench())
        source = str(HERE / "w5_function_return.sv")
        if sim == "iverilog":
            exe = td / "sim"
            run(["iverilog", "-g2012", "-s", "w5_tb", "-o", str(exe),
                 source, str(tb)], td)
            return rows(run(["vvp", str(exe)], td))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "w5_tb", source, str(tb)], td))


def main():
    source = HERE / "w5_function_return.sv"
    envelope = HERE / "w5_function_return.sv.json"
    with tempfile.NamedTemporaryFile(suffix=".json") as fresh:
        run(["python3", "extractors/sv/extract.py", "--top",
             "w5_function_return", "-o", fresh.name, str(source)])
        if Path(fresh.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    expected = ["000000b5", "00000065", "00000000", "00000000"]
    sims = ["iverilog"]
    if not shutil.which("iverilog"):
        raise RuntimeError("Icarus 13.0 is required")
    if shutil.which("xrun"):
        status, details = probe_xcelium()
        print(details)
        if status == 0:
            sims.append("xrun")
        elif status != 77:
            raise RuntimeError("Xcelium readiness probe failed")
    for sim in sims:
        got = simulate(sim)
        if got != expected:
            raise RuntimeError(f"{sim}: {got} != {expected}")
        print(f"{sim}: 4 rows MATCH oracle")
    print("canonical E: WRONG ANSWER; returns sign-extended 0xffffffb5 for a=8'hb5")


if __name__ == "__main__":
    main()
