#!/usr/bin/env python3
"""Receipt for a package function used in a parameter constant context."""

from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "wall_function_constant_context.sv"
ENVELOPE = HERE / "wall_function_constant_context.sv.json"
TB = """\
module tb;
  logic clk;
  logic [6:0] q;
  wall_function_constant_context dut(.clk(clk), .q(q));
  initial begin
    clk = 1'b0;
    #1 $display("ROW before=%b width=%0d", q, $bits(q));
    clk = 1'b1;
    #1 $display("ROW after=%b width=%0d", q, $bits(q));
    $finish;
  end
endmodule
"""
EXPECTED = [
    ["before=xxxxxxx", "width=7"],
    ["after=0000000", "width=7"],
]


def run(command, cwd=ROOT, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "wall_function_constant_context", "-o", generated.name,
             str(SOURCE)])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: package function constant context loads; WIDTH=7")

    with tempfile.TemporaryDirectory(prefix="sv-wall-function-constant-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(tb)], cwd=work)
        if rows(run(["vvp", str(exe)], cwd=work)) != EXPECTED:
            raise RuntimeError("Icarus Verilog 13.0 row mismatch")
    print("Icarus Verilog 13.0: 2 rows MATCH")

    xrun = Path("/opt/cadence/installs/XCELIUM2403/tools/bin/64bit/xrun")
    if not xrun.exists():
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    env = os.environ.copy()
    licenses = "5280@10.7.170.189,5280@10.7.135.9,5280@10.7.157.167"
    env["CDS_LIC_FILE"] = licenses
    env["LM_LICENSE_FILE"] = licenses
    with tempfile.TemporaryDirectory(prefix="sv-wall-function-constant-xcelium-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        output = run([str(xrun), "-sv", "-q", "-timescale", "1ns/1ps",
                      "-top", "tb", str(SOURCE), str(tb)], cwd=work, env=env)
    if rows(output) != EXPECTED:
        raise RuntimeError("Xcelium 24.03-s004 row mismatch")
    print("Xcelium 24.03-s004: 2 rows MATCH")


if __name__ == "__main__":
    main()
