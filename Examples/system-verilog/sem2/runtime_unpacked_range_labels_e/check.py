#!/usr/bin/env python3
"""Differential rows for signed and unsigned runtime unpacked labels."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "runtime_unpacked_range_labels_e.sv"
ENVELOPE = HERE / "runtime_unpacked_range_labels_e.sv.json"
EXPECTED = [
    "ROW neg2-u0 si=110 ui=000 outs=ef 57 b8 57 57 b8 57 ef 57 57",
    "ROW neg1-u1 si=111 ui=001 outs=57 b8 57 ef 57 57 57 57 57 57",
    "ROW zero-u2 si=000 ui=010 outs=57 57 57 57 b8 57 ef 57 57 ef",
    "ROW one-u3 si=001 ui=011 outs=b8 57 ef 57 57 ef 57 b8 57 57",
    "ROW two-u2 si=010 ui=010 outs=57 57 57 57 57 57 57 57 ef ef",
    "ROW three-u3 si=011 ui=011 outs=57 57 57 57 ef ef b8 b8 57 57",
    "ROW zero-u5 si=000 ui=101 outs=57 57 57 57 b8 57 ef 57 57 b8",
    "ROW x si=xxx ui=xxx outs=57 57 57 57 57 57 57 57 57 57",
    "ROW neg2-u6 si=110 ui=110 outs=ef 57 b8 57 57 57 57 57 57 57",
]
TB = r'''module tb;
  logic [7:0] v;
  logic signed [2:0] si;
  logic [2:0] ui;
  logic [7:0] n_s, n_u, d_s, d_u, z_s, z_u, a_s, a_u, p_s, p_u;
  runtime_unpacked_range_labels_e dut(.*);
  task row(input [8*16-1:0] label);
    #1 $display("ROW %0s si=%b ui=%b outs=%h %h %h %h %h %h %h %h %h %h",
      label, si, ui, n_s, n_u, d_s, d_u, z_s, z_u, a_s, a_u, p_s, p_u);
  endtask
  initial begin
    v=8'haa;
    si=3'b110; ui=3'b000; row("neg2-u0");
    si=3'b111; ui=3'b001; row("neg1-u1");
    si=3'b000; ui=3'b010; row("zero-u2");
    si=3'b001; ui=3'b011; row("one-u3");
    si=3'b010; ui=3'b010; row("two-u2");
    si=3'b011; ui=3'b011; row("three-u3");
    si=3'b000; ui=3'b101; row("zero-u5");
    si=3'bxxx; ui=3'bxxx; row("x");
    si=3'b110; ui=3'b110; row("neg2-u6");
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
         "runtime_unpacked_range_labels_e", str(SOURCE.relative_to(ROOT))], ROOT)
    if ENVELOPE.read_bytes() != expected_envelope:
        raise RuntimeError("committed envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: signed/unsigned range rows MATCH")
    with tempfile.TemporaryDirectory(prefix="sv-runtime-range-", dir=ROOT / "tmp") as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(tb)], work)
        check_rows(run([str(exe)], work))
    print("Icarus Verilog 13.0: 9 signed/unsigned rows MATCH")
    if shutil.which("xrun") is None:
        print("Xcelium 24.03-s004: unavailable; no oracle result claimed")
        return
    with tempfile.TemporaryDirectory(prefix="sv-runtime-range-xrun-", dir=ROOT / "tmp") as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        check_rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                        "-top", "tb", str(SOURCE), str(tb)], work))
    print("Xcelium 24.03-s004: 9 signed/unsigned rows MATCH")


if __name__ == "__main__":
    main()
