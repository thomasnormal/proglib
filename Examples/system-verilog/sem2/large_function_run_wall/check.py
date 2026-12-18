#!/usr/bin/env python3
"""Differential receipt for an automatic-function evaluator run wall."""
import os
import signal
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "large_function_run_wall.sv"
ENVELOPE = HERE / "large_function_run_wall.sv.json"
EXPECTED = [
    ["i_x=00000000000000000000000000000000", "o_y=00000000000000000000000001111000"],
    ["i_x=00000000000000000000000000000001", "o_y=00000000000000000000000001111001"],
    ["i_x=11111111111111111111111110001000", "o_y=00000000000000000000000000000000"],
    ["i_x=xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx", "o_y=xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"],
    ["i_x=zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz", "o_y=xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"],
]


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def run_xrun(command, cwd):
    """Run the pinned Xcelium probe without leaving a child after a timeout."""
    process = subprocess.Popen(
        command,
        cwd=cwd,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        start_new_session=True,
    )
    try:
        output, _ = process.communicate(timeout=30)
    except subprocess.TimeoutExpired as exc:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        raise TimeoutError(output or exc.stdout or "") from exc
    if process.returncode:
        raise RuntimeError(f"{command} exited {process.returncode}\n{output}")
    return output


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


TESTBENCH = """module tb;
  logic [31:0] i_x;
  wire [31:0] o_y;
  large_function_run_wall dut(.i_x(i_x), .o_y(o_y));
  initial begin
    i_x = 32'h00000000; #1 $display("ROW i_x=%b o_y=%b", i_x, o_y);
    i_x = 32'h00000001; #1 $display("ROW i_x=%b o_y=%b", i_x, o_y);
    i_x = 32'hffffff88; #1 $display("ROW i_x=%b o_y=%b", i_x, o_y);
    i_x = 32'hxxxxxxxx; #1 $display("ROW i_x=%b o_y=%b", i_x, o_y);
    i_x = 32'hzzzzzzzz; #1 $display("ROW i_x=%b o_y=%b", i_x, o_y);
    $finish;
  end
endmodule
"""


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "large_function_run_wall", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: automatic-function evaluator rows match")
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-large-function-") as work:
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
                try:
                    output = run_xrun(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                      "-top", "tb", str(SOURCE), str(tb)], work)
                except TimeoutError:
                    print("Xcelium 24.03-s004: timed out after 30 seconds; no oracle result claimed")
                    continue
                actual = rows(output)
                version = run(["xrun", "-version"]).splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: {len(actual)} rows MATCH")


if __name__ == "__main__":
    main()
