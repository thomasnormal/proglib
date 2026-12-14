#!/usr/bin/env python3
"""Receipt for zero-parameter nested generate expansion."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "surface_fuel_0param_e.sv"
ENVELOPE = HERE / "surface_fuel_0param_e.sv.json"
ZERO = "0" * 144
ONES = "1" * 144
EXPECTED = [[f"i_a={ZERO}", f"o_y={ZERO}"],
            [f"i_a={ONES}", f"o_y={ONES}"]]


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
    testbench = """module surface_fuel_0param_e_tb;
  logic [143:0] i_a;
  wire [143:0] o_y;
  surface_fuel_0param_e dut(.i_a(i_a), .o_y(o_y));
  initial begin
    i_a = {144{1'b0}}; #1 $display("ROW i_a=%b o_y=%b", i_a, o_y);
    i_a = {144{1'b1}}; #1 $display("ROW i_a=%b o_y=%b", i_a, o_y);
    $finish;
  end
endmodule
"""
    with tempfile.TemporaryDirectory(prefix="sv-surface-fuel-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "surface_fuel_0param_e_tb",
                 "-o", str(exe), str(SOURCE), str(tb)], cwd=work)
            return rows(run(["vvp", str(exe)], cwd=work))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "surface_fuel_0param_e_tb", str(SOURCE), str(tb)],
                        cwd=work))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "surface_fuel_0param_e",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: 144 generated assignments admitted")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    version = run(["iverilog", "-V"]).splitlines()[0]
    if source_rows("iverilog") != EXPECTED:
        raise RuntimeError("Icarus row mismatch")
    print(f"{version}: 2 rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    if source_rows("xrun") != EXPECTED:
        raise RuntimeError("Xcelium row mismatch")
    print(run(["xrun", "-version"]).splitlines()[0] + ": 2 rows MATCH")


if __name__ == "__main__":
    main()
