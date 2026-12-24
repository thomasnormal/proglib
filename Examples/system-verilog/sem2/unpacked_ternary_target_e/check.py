#!/usr/bin/env python3
"""Differential rows for a ternary-indexed unpacked-array assignment target."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "unpacked_ternary_target_e.sv"
ENVELOPE = HERE / "unpacked_ternary_target_e.sv.json"
EXPECTED = [
    "ROW x i=x y0=x y1=x",
    "ROW zero i=0 y0=x y1=1",
    "ROW one i=1 y0=1 y1=1",
]
TB = r'''module tb;
  logic i, a;
  logic y0, y1;
  unpacked_ternary_target_e dut(.i(i), .a(a), .y0(y0), .y1(y1));
  task row(input [8*8-1:0] label);
    #1 $display("ROW %0s i=%b y0=%b y1=%b", label, i, y0, y1);
  endtask
  initial begin
    a=1'b1; i=1'bx; row("x");
    i=1'b0; row("zero");
    i=1'b1; row("one");
    $finish;
  end
endmodule
'''


def run(command, cwd=ROOT, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.communicate()
        raise RuntimeError(f"timeout: {' '.join(command)}")
    if process.returncode:
        raise RuntimeError(f"exit {process.returncode}: {' '.join(command)}\n{output}")
    return output


def check_rows(output):
    rows = [line for line in output.splitlines() if line.startswith("ROW ")]
    if rows != EXPECTED:
        raise RuntimeError(f"rows mismatch: {rows} != {EXPECTED}\n{output}")


def main():
    expected_envelope = ENVELOPE.read_bytes()
    run(["python3", "extractors/sv/extract.py", "--top",
         "unpacked_ternary_target_e", str(SOURCE.relative_to(ROOT))], ROOT)
    if ENVELOPE.read_bytes() != expected_envelope:
        raise RuntimeError("committed envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: ternary unpacked target rows MATCH")

    with tempfile.TemporaryDirectory(prefix="sv-ternary-unpacked-", dir=ROOT / "tmp") as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(tb)], work)
        check_rows(run([str(exe)], work))
    print("Icarus Verilog 13.0: 3 rows MATCH")

    if shutil.which("xrun") is None:
        print("Xcelium 24.03-s004: unavailable; no oracle result claimed")
        return
    with tempfile.TemporaryDirectory(prefix="sv-ternary-unpacked-xrun-", dir=ROOT / "tmp") as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        check_rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                        "-top", "tb", str(SOURCE), str(tb)], work))
    print("Xcelium 24.03-s004: 3 rows MATCH")


if __name__ == "__main__":
    main()
