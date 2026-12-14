#!/usr/bin/env python3
"""Receipt for context-directed unbased-unsized constant comparison."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "unbased_fill_const_e.sv"
ENVELOPE = HERE / "unbased_fill_const_e.sv.json"
EXPECTED = [
    ["i_a=00", "o_default=00", "o_zero=01"],
    ["i_a=01", "o_default=01", "o_zero=00"],
    ["i_a=10", "o_default=10", "o_zero=11"],
    ["i_a=11", "o_default=11", "o_zero=10"],
]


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


def source_rows(simulator):
    testbench = """module unbased_fill_const_e_tb;
  logic [1:0] i_a;
  wire [1:0] o_default, o_zero;
  unbased_fill_const_e dut(.i_a(i_a), .o_y(o_default));
  unbased_fill_const_e #(.LIM(4'd0)) dut_zero(.i_a(i_a), .o_y(o_zero));
  initial begin
    i_a=2'b00; #1 $display("ROW i_a=%b o_default=%b o_zero=%b", i_a, o_default, o_zero);
    i_a=2'b01; #1 $display("ROW i_a=%b o_default=%b o_zero=%b", i_a, o_default, o_zero);
    i_a=2'b10; #1 $display("ROW i_a=%b o_default=%b o_zero=%b", i_a, o_default, o_zero);
    i_a=2'b11; #1 $display("ROW i_a=%b o_default=%b o_zero=%b", i_a, o_default, o_zero);
    $finish;
  end
endmodule
"""
    with tempfile.TemporaryDirectory(prefix="sv-unbased-fill-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "unbased_fill_const_e_tb",
                 "-o", str(exe), str(SOURCE), str(tb)], cwd=work)
            return rows(run(["vvp", str(exe)], cwd=work))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "unbased_fill_const_e_tb", str(SOURCE), str(tb)],
                        cwd=work))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "unbased_fill_const_e",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: context-directed '0 comparison admitted")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    version = run(["iverilog", "-V"]).splitlines()[0]
    if source_rows("iverilog") != EXPECTED:
        raise RuntimeError("Icarus row mismatch")
    print(f"{version}: 4 rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    if source_rows("xrun") != EXPECTED:
        raise RuntimeError("Xcelium row mismatch")
    print(run(["xrun", "-version"]).splitlines()[0] + ": 4 rows MATCH")


if __name__ == "__main__":
    main()
