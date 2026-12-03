#!/usr/bin/env python3
"""Differential receipt for a source-shaped function loop."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "function_loop_runtime_e.sv"
ENVELOPE = HERE / "function_loop_runtime_e.sv.json"
EXPECTED = [
    ["a=0", "y=00"], ["a=1", "y=01"], ["a=5", "y=02"],
    ["a=f", "y=04"], ["a=x", "y=xx"], ["a=x1z0", "y=xx"],
]


def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def source_rows(simulator):
    testbench = """module tb;
  logic [3:0] a;
  wire [7:0] y;
  function_loop_runtime_e dut(.a(a), .y(y));
  initial begin
    a = 4'h0; #1 $display("ROW a=0 y=%h", y);
    a = 4'h1; #1 $display("ROW a=1 y=%h", y);
    a = 4'h5; #1 $display("ROW a=5 y=%h", y);
    a = 4'hf; #1 $display("ROW a=f y=%h", y);
    a = 4'hx; #1 $display("ROW a=x y=%h", y);
    a = 4'bx1z0; #1 $display("ROW a=x1z0 y=%h", y);
    $finish;
  end
endmodule
"""
    with tempfile.TemporaryDirectory(prefix="sv-function-loop-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb)], cwd=work)
            return rows(run(["vvp", str(exe)], cwd=work).stdout)
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb", str(SOURCE), str(tb)], cwd=work).stdout)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "function_loop_runtime_e",
             "--retain-proc-rewrites", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: function loop admitted; 6 rows MATCH")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    if source_rows("iverilog") != EXPECTED:
        raise RuntimeError("Icarus row mismatch")
    print(run(["iverilog", "-V"]).stdout.splitlines()[0] + ": 6 rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    if source_rows("xrun") != EXPECTED:
        raise RuntimeError("Xcelium row mismatch")
    print(run(["xrun", "-version"]).stdout.splitlines()[0] + ": 6 rows MATCH")


if __name__ == "__main__":
    main()
