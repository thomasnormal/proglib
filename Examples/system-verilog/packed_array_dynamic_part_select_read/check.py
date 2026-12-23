#!/usr/bin/env python3
"""Differential rows for ascending run-time indexed part-select reads."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = HERE / "packed_array_dynamic_part_select_read.sv"
ENVELOPE = HERE / "packed_array_dynamic_part_select_read.sv.json"

ROWS = [
    ["a=10110010", "index=00000", "plus=1011", "minus=xxx1"],
    ["a=10110010", "index=00001", "plus=0110", "minus=xx10"],
    ["a=10110010", "index=00110", "plus=10xx", "minus=1001"],
    ["a=10110010", "index=00111", "plus=0xxx", "minus=0010"],
    ["a=10110010", "index=11111", "plus=xxxx", "minus=xxxx"],
    ["a=10x10010", "index=00001", "plus=0x10", "minus=xx10"],
    ["a=1z110010", "index=00001", "plus=z110", "minus=xx1z"],
    ["a=10110010", "index=x0001", "plus=xxxx", "minus=xxxx"],
    ["a=10110010", "index=z0001", "plus=xxxx", "minus=xxxx"],
]

XCELIUM_ROWS = [
    ["a=10110010", "index=00000", "plus=1011", "minus=xxxx"],
    ["a=10110010", "index=00001", "plus=0110", "minus=xxxx"],
    ["a=10110010", "index=00110", "plus=xxxx", "minus=1001"],
    ["a=10110010", "index=00111", "plus=xxxx", "minus=0010"],
    ["a=10110010", "index=11111", "plus=xxxx", "minus=xxxx"],
    ["a=10x10010", "index=00001", "plus=0x10", "minus=xxxx"],
    ["a=1z110010", "index=00001", "plus=z110", "minus=xxxx"],
    ["a=10110010", "index=x0001", "plus=xxxx", "minus=xxxx"],
    ["a=10110010", "index=z0001", "plus=xxxx", "minus=xxxx"],
]


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def parsed(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def simulator_rows(simulator):
    testbench = """module tb;
  logic [0:7] a;
  logic [4:0] index;
  wire [3:0] plus_read, minus_read;
  top dut(.value(a), .index(index), .plus_read(plus_read), .minus_read(minus_read));
  task row(input integer i);
    begin index = i; #1;
      $display("ROW a=%b index=%b plus=%b minus=%b", a, index, plus_read, minus_read);
    end
  endtask
  initial begin
    a = 8'b10110010;
    row(0); row(1); row(6); row(7); row(31);
    a = 8'b10x10010; row(1);
    a = 8'b1z110010; row(1);
    a = 8'b10110010; index = 5'bx0001; #1;
    $display("ROW a=%b index=%b plus=%b minus=%b", a, index, plus_read, minus_read);
    index = 5'bz0001; #1;
    $display("ROW a=%b index=%b plus=%b minus=%b", a, index, plus_read, minus_read);
    $finish;
  end
endmodule
"""
    with tempfile.TemporaryDirectory(prefix="sv-ascending-read-") as directory:
        work = Path(directory)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb)], cwd=work)
            output = run(["vvp", str(exe)], cwd=work)
        else:
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb)], cwd=work)
    return parsed(output)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "top",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    actual = simulator_rows("iverilog")
    if actual != ROWS:
        raise RuntimeError(f"iverilog: {actual} != {ROWS}")
    print(f"Icarus: {len(actual)} rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium: no result (binary unavailable)")
        return
    actual = simulator_rows("xrun")
    if actual != XCELIUM_ROWS:
        raise RuntimeError(f"xrun: {actual} != {XCELIUM_ROWS}")
    print(f"Xcelium: {len(actual)} rows MATCH (partial overhang whole-x behavior)")


if __name__ == "__main__":
    main()
