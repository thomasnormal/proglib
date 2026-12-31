#!/usr/bin/env python3
"""Differential rows for the packed-select flat-offset fixture."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = HERE / "packed_select_flat_mapping.sv"
ENVELOPE = HERE / "packed_select_flat_mapping.sv.json"

Icarus_ROWS = [
    "ROW i=0 asc=10110010 desc=10110010 nz=10110010 ap=1011 am=xxx1 dp=0010 dm=0xxx mix=1100 np=xxx1 nm=xxxx wr=10111010",
    "ROW i=1 asc=10110010 desc=10110010 nz=10110010 ap=0110 am=xx10 dp=1001 dm=10xx mix=x110 np=xx10 nm=xxxx wr=10110100",
    "ROW i=6 asc=10110010 desc=10110010 nz=10110010 ap=10xx am=1001 dp=xx10 dm=0110 mix=xxxx np=1001 nm=1011 wr=10110010",
    "ROW i=7 asc=10110010 desc=10110010 nz=10110010 ap=0xxx am=0010 dp=xxx1 dm=1011 mix=xxxx np=0010 nm=0110 wr=00110010",
    "ROW i=15 asc=10110010 desc=10110010 nz=10110010 ap=xxxx am=xxxx dp=xxxx dm=xxxx mix=xxxx np=xxxx nm=xxxx wr=10110010",
    "ROW i=x asc=10110010 desc=10110010 nz=10110010 ap=xxxx am=xxxx dp=xxxx dm=xxxx mix=xxxx np=xxxx nm=xxxx wr=10110010",
]
XCELIUM_ROWS = [
    "ROW i=0 asc=10110010 desc=10110010 nz=10110010 ap=1011 am=xxxx dp=0010 dm=xxxx mix=1100 np=xxxx nm=xxxx wr=10111010",
    "ROW i=1 asc=10110010 desc=10110010 nz=10110010 ap=0110 am=xxxx dp=1001 dm=xxxx mix=xxxx np=xxxx nm=xxxx wr=10110100",
    "ROW i=6 asc=10110010 desc=10110010 nz=10110010 ap=xxxx am=1001 dp=xxxx dm=0110 mix=xxxx np=1001 nm=1011 wr=10110010",
    "ROW i=7 asc=10110010 desc=10110010 nz=10110010 ap=xxxx am=0010 dp=xxxx dm=1011 mix=xxxx np=0010 nm=0110 wr=10110010",
    "ROW i=15 asc=10110010 desc=10110010 nz=10110010 ap=xxxx am=xxxx dp=xxxx dm=xxxx mix=xxxx np=xxxx nm=xxxx wr=10110010",
    "ROW i=x asc=10110010 desc=10110010 nz=10110010 ap=xxxx am=xxxx dp=xxxx dm=xxxx mix=xxxx np=xxxx nm=xxxx wr=10110010",
]

TESTBENCH = r'''module tb;
  logic [0:7] asc;
  logic [7:0] desc;
  logic [3:10] nonzero;
  logic [3:0] index;
  logic [0:1][3:0] mixed;
  logic [3:0] asc_plus, asc_minus, desc_plus, desc_minus, mixed_read;
  logic [3:0] nonzero_plus, nonzero_minus;
  logic [7:0] write_result;
  packed_select_flat_mapping dut(.*);
  task row(input integer i);
    begin index = i; #1;
      $display("ROW i=%0d asc=%b desc=%b nz=%b ap=%b am=%b dp=%b dm=%b mix=%b np=%b nm=%b wr=%b",
               i, asc, desc, nonzero, asc_plus, asc_minus, desc_plus, desc_minus,
               mixed_read, nonzero_plus, nonzero_minus, write_result);
    end
  endtask
  initial begin
    asc=8'b10110010; desc=8'b10110010; nonzero=8'b10110010; mixed=8'b11001010;
    row(0); row(1); row(6); row(7); row(15);
    index=4'bx001; #1;
    $display("ROW i=x asc=%b desc=%b nz=%b ap=%b am=%b dp=%b dm=%b mix=%b np=%b nm=%b wr=%b",
             asc, desc, nonzero, asc_plus, asc_minus, desc_plus, desc_minus,
             mixed_read, nonzero_plus, nonzero_minus, write_result);
    $finish;
  end
endmodule
'''


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line.strip() for line in output.splitlines() if line.startswith("ROW ")]


def simulator_rows(simulator):
    with tempfile.TemporaryDirectory(prefix="sv-packed-select-") as directory:
        work = Path(directory)
        tb = work / "tb.sv"
        tb.write_text(TESTBENCH)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb)], cwd=work)
            return rows(run(["vvp", str(exe)], cwd=work))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb", str(SOURCE), str(tb)], cwd=work))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "packed_select_flat_mapping",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    actual = simulator_rows("iverilog")
    if actual != Icarus_ROWS:
        raise RuntimeError(f"Icarus rows differ\n{actual}\n{Icarus_ROWS}")
    print(f"Icarus: {len(actual)} rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium: no result (binary unavailable)")
        return
    actual = simulator_rows("xrun")
    if actual != XCELIUM_ROWS:
        raise RuntimeError(f"Xcelium rows differ\n{actual}\n{XCELIUM_ROWS}")
    print(f"Xcelium: {len(actual)} rows MATCH")


if __name__ == "__main__":
    main()
