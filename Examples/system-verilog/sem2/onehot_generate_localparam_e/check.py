#!/usr/bin/env python3
"""Check the parser-native generate-for localparam acceptance."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "harness/sv"))
from xcelium_probe import probe_xcelium

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "onehot_generate_localparam_e.sv"
ENVELOPE = HERE / "onehot_generate_localparam_e.sv.json"


def run(args, cwd=ROOT, check=True):
    result = subprocess.run(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    return [line.split("o_pick=", 1)[1] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as temporary:
        run(["python3", "extractors/sv/extract.py", "--top",
             "onehot_generate_localparam_e", "-o", temporary.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(temporary.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: generate-for localparam accepted")

    expected = ["00", "01", "10", "11", "0x", "x0", "x1", "1x"]
    testbench = r'''module onehot_generate_localparam_e_tb;
  logic [1:0] i_req = 2'b00;
  wire [1:0] o_pick;
  onehot_generate_localparam_e dut(.i_req(i_req), .o_pick(o_pick));
  task automatic row(input integer i);
    $display("ROW %0d i_req=%b o_pick=%b", i, i_req, o_pick);
  endtask
  initial begin
    #1 row(0);
    i_req = 2'b01; #1 row(1);
    i_req = 2'b10; #1 row(2);
    i_req = 2'b11; #1 row(3);
    i_req = 2'b0x; #1 row(4);
    i_req = 2'bx0; #1 row(5);
    i_req = 2'bz1; #1 row(6);
    i_req = 2'b1z; #1 row(7);
    $finish;
  end
endmodule
'''
    if shutil.which("iverilog"):
        with tempfile.TemporaryDirectory(prefix="sv-onehot-generate-localparam-") as work:
            tb = Path(work) / "tb.sv"
            tb.write_text(testbench)
            executable = str(Path(work) / "sim")
            run(["iverilog", "-g2012", "-s", "onehot_generate_localparam_e_tb",
                 "-o", executable, str(SOURCE), str(tb)], work)
            output = run(["vvp", executable], work).stdout
        if rows(output) != expected:
            raise RuntimeError(f"Icarus rows {rows(output)} != {expected}")
        print("Icarus Verilog 13.0: 8 source rows MATCH")
    else:
        print("no Icarus result: iverilog unavailable")

    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-onehot-generate-localparam-xrun-") as work:
            tb = Path(work) / "tb.sv"
            tb.write_text(testbench)
            result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "onehot_generate_localparam_e_tb",
                          str(SOURCE), str(tb)], work, check=False)
        if rows(result.stdout) != expected:
            raise RuntimeError(f"Xcelium rows {rows(result.stdout)} != {expected}")
        print("Xcelium 24.03-s004: 8 source rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
