#!/usr/bin/env python3
"""Differential receipt for scoped package-member $bits."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "scoped_member_bits_e.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")
EXPECTED = ["ROW a=00000000 b=00000000", "ROW a=10100101 b=10100101",
           "ROW a=xxxxxxxx b=xxxxxxxx", "ROW a=zzzzzzzz b=zzzzzzzz"]


def run(command, cwd=ROOT):
    process = subprocess.run(command, cwd=cwd, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             timeout=180, check=False)
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{process.stdout}")
    return process.stdout


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "m", "-o",
             generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: scoped package-member $bits accepted with W=8")
    testbench = '''module scoped_member_bits_e_tb;
  logic [7:0] a;
  wire [7:0] b;
  m dut(.a(a), .b(b));
  task automatic row;
    $display("ROW a=%b b=%b", a, b);
  endtask
  initial begin
    a = 8'b0; #1 row();
    a = 8'ha5; #1 row();
    a = 8'bxxxxxxxx; #1 row();
    a = 8'bzzzzzzzz; #1 row();
    $finish;
  end
endmodule
'''
    if shutil.which("iverilog"):
        with tempfile.TemporaryDirectory(prefix="sv-scoped-member-bits-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(testbench)
            executable = work / "sim"
            run(["iverilog", "-g2012", "-s", "scoped_member_bits_e_tb", "-o",
                 str(executable), str(SOURCE), str(tb)], work)
            rows = [line for line in run(["vvp", str(executable)], work).splitlines()
                    if line.startswith("ROW ")]
        if rows != EXPECTED:
            raise RuntimeError(f"Icarus rows {rows} != {EXPECTED}")
        print("Icarus Verilog 13.0: 4 source rows MATCH")
    else:
        print("no Icarus result: iverilog unavailable")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-scoped-member-bits-xrun-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(testbench)
            result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                          "scoped_member_bits_e_tb", str(SOURCE), str(tb)], work)
        rows = [line for line in result.splitlines() if line.startswith("ROW ")]
        if rows != EXPECTED:
            raise RuntimeError(f"Xcelium rows {rows} != {EXPECTED}")
        print("Xcelium 24.03-s004: 4 source rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
