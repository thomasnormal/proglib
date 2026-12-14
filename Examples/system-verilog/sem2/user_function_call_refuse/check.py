#!/usr/bin/env python3
"""Differential receipt for a continuous user-function call refusal."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "user_function_call_refuse.sv"
ENVELOPE = HERE / "user_function_call_refuse.sv.json"
EXPECTED = [["a=00000000", "y=00000000"],
            ["a=00000001", "y=00000010"],
            ["a=10000000", "y=00000000"],
            ["a=11111111", "y=11111110"],
            ["a=xxxxxxxx", "y=xxxxxxxx"],
            ["a=zzzzzzzz", "y=xxxxxxxx"]]


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


TESTBENCH = """module tb;
  logic [7:0] a;
  wire [7:0] y;
  user_function_call_refuse dut(.a(a), .y(y));
  initial begin
    a = 8'h00; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'h01; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'h80; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'hff; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'hxx; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'hzz; #1 $display("ROW a=%b y=%b", a, y);
    $finish;
  end
endmodule
"""


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "user_function_call_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: exact user-function call refusal")
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-user-function-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TESTBENCH)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], work)
                actual = rows(run(["vvp", str(exe)], work))
                version = run(["iverilog", "-V"]).splitlines()[0]
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(SOURCE), str(tb)], work))
                version = run(["xrun", "-version"]).splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: 6 rows MATCH")


if __name__ == "__main__":
    main()
