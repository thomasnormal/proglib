#!/usr/bin/env python3
"""Differential rows for a run-time fixed unpacked-array assignment target."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "dynamic_unpacked_target_e.sv"
ENVELOPE = HERE / "dynamic_unpacked_target_e.sv.json"
EXPECTED = [
    "ROW known index=01 observed=11101010",
    "ROW x-index index=xx observed=01100000",
    "ROW other index=11 observed=10001010",
]
TB = r'''module tb;
  logic [7:0] value;
  logic [1:0] index;
  logic [7:0] observed;
  dynamic_unpacked_target_e dut(.value(value), .index(index), .observed(observed));
  task row(input [8*16-1:0] label);
    #1 $display("ROW %0s index=%b observed=%b", label, index, observed);
  endtask
  initial begin
    value=8'haa; index=2'b01; row("known");
    value=8'haa; index=2'bxx; row("x-index");
    value=8'haa; index=2'b11; row("other");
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


def main():
    expected_envelope = ENVELOPE.read_bytes()
    run(["python3", "extractors/sv/extract.py", "--top", "dynamic_unpacked_target_e", str(SOURCE.relative_to(ROOT))], ROOT)
    if ENVELOPE.read_bytes() != expected_envelope:
        raise RuntimeError("committed envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: dynamic unpacked target known/x rows MATCH")

    with tempfile.TemporaryDirectory(prefix="sv-dynamic-unpacked-", dir=ROOT / "tmp") as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(tb)], work)
        output = run([str(exe)], work)
    rows = [line for line in output.splitlines() if line.startswith("ROW ")]
    if rows != EXPECTED:
        raise RuntimeError(f"Icarus rows mismatch: {rows} != {EXPECTED}\n{output}")
    print("Icarus Verilog 13.0: 3 rows MATCH")

    if shutil.which("xrun") is None:
        print("Xcelium 24.03-s004: unavailable; no oracle result claimed")
        return
    with tempfile.TemporaryDirectory(prefix="sv-dynamic-unpacked-xrun-", dir=ROOT / "tmp") as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                      "-top", "tb", str(SOURCE), str(tb)], work)
    rows = [line for line in output.splitlines() if line.startswith("ROW ")]
    if rows != EXPECTED:
        raise RuntimeError(f"Xcelium rows mismatch: {rows} != {EXPECTED}\n{output}")
    print("Xcelium 24.03-s004: 3 rows MATCH")


if __name__ == "__main__":
    main()
