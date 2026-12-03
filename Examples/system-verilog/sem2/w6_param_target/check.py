#!/usr/bin/env python3
"""Differential receipt for the canonical-E narrow-target containment."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "harness/sv"))
from xcelium_probe import probe_xcelium


def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}\n{out}{err}")
    return out


def rows(output):
    return [line.split("=", 1)[1] for line in output.splitlines()
            if line.startswith("ROW ")]


def testbench(top, width):
    rows = (
        ("1111111111111111", "0000000000000001"),
        ("1000000000000001", "1111111111111111"),
        ("1x0z010110110101", "00000000000z0000"),
        ("0111111111111111", "1000000000000000"),
        ("0000000000000000", "0000000000000000"),
        ("1010010110100101", "0101101001011010"),
    )
    assigns = "\n".join(
        f"    a16 = 16'b{a}; b16 = 16'b{b}; #1 $display(\"ROW y=%h\", y);"
        for a, b in rows)
    return f'''module w6_tb;
  logic [15:0] a16;
  logic [15:0] b16;
  wire [63:0] y;
  {top} #(.W({width})) dut(.a16(a16), .b16(b16), .y(y));
  initial begin
{assigns}
    $finish;
  end
endmodule
'''


def simulate(sim, source, top, width):
    with tempfile.TemporaryDirectory(prefix="sv-w6-target-") as td:
        td = Path(td)
        tb = td / "tb.sv"
        tb.write_text(testbench(top, width))
        src = str(HERE / source)
        if sim == "iverilog":
            exe = td / "sim"
            run(["iverilog", "-g2012", "-s", "w6_tb", "-o", str(exe),
                 src, str(tb)], td)
            return rows(run(["vvp", str(exe)], td))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "w6_tb", src, str(tb)], td))


def main():
    sources = (
        ("q18_param_target_xor.sv", "q18_param_target_xor", "be"),
        ("q36_param_target_sig.sv", "q36_param_target_sig", "b5"),
    )
    for source, top, value in sources:
        env = HERE / (source + ".json")
        with tempfile.NamedTemporaryFile(suffix=".json") as tmp:
            run(["python3", "extractors/sv/extract.py", "--top", top,
                 "-o", tmp.name, str(HERE / source)])
            if Path(tmp.name).read_bytes() != env.read_bytes():
                raise RuntimeError(f"stale envelope: {env}")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    if not shutil.which("iverilog"):
        raise RuntimeError("Icarus 13.0 is required")
    sims = ["iverilog"]
    if shutil.which("xrun"):
        status, details = probe_xcelium()
        print(details)
        if status == 0:
            sims.append("xrun")
        elif status != 77:
            raise RuntimeError("Xcelium readiness probe failed")
    expected = {
        ("q18_param_target_xor", 16): ["000000000000fffe", "0000000000007ffe", "000000000000X5X5", "000000000000ffff", "0000000000000000", "000000000000ffff"],
        ("q18_param_target_xor", 8): ["00000000000000fe", "00000000000000fe", "00000000000000X5", "00000000000000ff", "0000000000000000", "00000000000000ff"],
        ("q18_param_target_xor", 32): ["000000000000fffe", "0000000000007ffe", "000000000000X5X5", "000000000000ffff", "0000000000000000", "000000000000ffff"],
        ("q36_param_target_sig", 16): ["000000000000ffff", "0000000000008001", "000000000000X5b5", "0000000000007fff", "0000000000000000", "000000000000a5a5"],
        ("q36_param_target_sig", 8): ["00000000000000ff", "0000000000000001", "00000000000000b5", "00000000000000ff", "0000000000000000", "00000000000000a5"],
        ("q36_param_target_sig", 32): ["000000000000ffff", "0000000000008001", "000000000000X5b5", "0000000000007fff", "0000000000000000", "000000000000a5a5"],
    }
    for sim in sims:
        for source, top, _value in sources:
            for width in (16, 8, 32):
                got = [row.upper() for row in simulate(sim, source, top, width)]
                want = [row.upper() for row in expected[(top, width)]]
                if got != want:
                    raise RuntimeError(f"{sim} {top} W={width}: {got} != {want}")
                print(f"{sim}: {top} W={width} 6 rows MATCH oracle")
    print("canonical E: Resize:target-narrower-than-expression refusal MATCH")


if __name__ == "__main__":
    main()
