#!/usr/bin/env python3
from pathlib import Path
import os
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [
    "ROW idx=0 ent=000011110 v=0",
    "ROW idx=1 ent=111100001 v=0",
    "ROW idx=2 ent=010101000 v=0",
    "ROW idx=3 ent=101010111 v=0",
    "ROW idx=0 ent=xxxxxxxxx v=x",
]


def run(args, cwd=ROOT):
    p = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def rows(out):
    return [line for line in out.splitlines() if line.startswith("ROW ")]


def tb():
    return '''module tb;
  logic [35:0] tbl; logic [1:0] idx;
  wire [8:0] o_ent; wire o_v;
  packed_struct_array_member_read_e dut(.tbl(tbl), .idx(idx), .o_ent(o_ent), .o_v(o_v));
  initial begin
    tbl = 36'b101010111_010101000_111100001_000011110; idx = 0; #1 $display("ROW idx=%0d ent=%b v=%b", idx, o_ent, o_v);
    idx = 1; #1 $display("ROW idx=%0d ent=%b v=%b", idx, o_ent, o_v);
    idx = 2; #1 $display("ROW idx=%0d ent=%b v=%b", idx, o_ent, o_v);
    idx = 3; #1 $display("ROW idx=%0d ent=%b v=%b", idx, o_ent, o_v);
    tbl = 36'bx; idx = 0; #1 $display("ROW idx=%0d ent=%b v=%b", idx, o_ent, o_v);
    $finish;
  end
endmodule
'''


def main():
    source = HERE / "packed_struct_array_member_read_e.sv"
    generated = HERE / "packed_struct_array_member_read_e.sv.json"
    with tempfile.TemporaryDirectory(prefix="sv-packed-struct-member-") as work:
        work = Path(work)
        tb_path = work / "tb.sv"
        tb_path.write_text(tb())
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(source), str(tb_path)], work)
        actual = rows(run(["vvp", str(exe)], work))
    if actual != EXPECTED:
        raise RuntimeError(f"iverilog: {actual!r} != {EXPECTED!r}")
    print("Icarus Verilog 13.0: 5 source rows MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-packed-struct-member-xrun-") as work:
            work = Path(work)
            tb_path = work / "tb.sv"
            tb_path.write_text(tb())
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                               "-top", "tb", str(source), str(tb_path)], work))
        if actual != EXPECTED:
            raise RuntimeError(f"xrun: {actual!r} != {EXPECTED!r}")
        print("Xcelium 24.03-s004: 5 source rows MATCH")
    # Lean's #guard checks are silent on success.  The companion theorem
    # already pins the exact refusal message, so the process status is the
    # observable checker result here.
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary E: loud MemberAccessExpression:packed-array-chain refusal")


if __name__ == "__main__":
    import shutil
    main()
