#!/usr/bin/env python3
"""Differential rows for a constant-generate guard expression."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "generate_guard_expr_e.sv"


def run(command, cwd):
    process = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=180, check=False)
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{process.stdout}")
    return process.stdout


def rows(simulator, width):
    expected = ["0", "1", "x", "z"] if width == 2 else ["0", "0", "0", "0"]
    with tempfile.TemporaryDirectory(prefix="sv-generate-guard-", dir=ROOT) as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(f"""module tb;
  logic a;
  wire y;
  generate_guard_expr_e #(.WIDTH({width})) dut(.a(a), .y(y));
  initial begin
    a = 1'b0; #1 $display("ROW %b", y);
    a = 1'b1; #1 $display("ROW %b", y);
    a = 1'bx; #1 $display("ROW %b", y);
    a = 1'bz; #1 $display("ROW %b", y);
    $finish;
  end
endmodule
""")
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(tb)], work)
            output = run(["vvp", str(exe)], work)
        else:
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                          str(SOURCE), str(tb)], work)
    actual = [line.split()[1] for line in output.splitlines() if line.startswith("ROW ")]
    if actual != expected:
        raise RuntimeError(f"{simulator}/WIDTH={width}: {actual} != {expected}")
    return actual


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")], ROOT)
    print("canonical E: 8 rows MATCH")
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            continue
        for width in (2, 1):
            actual = rows(simulator, width)
            version = run(["iverilog", "-V"] if simulator == "iverilog" else ["xrun", "-version"], ROOT)
            print(f"{simulator} {version.splitlines()[0]} WIDTH={width}: {len(actual)} rows MATCH")


if __name__ == "__main__":
    main()
