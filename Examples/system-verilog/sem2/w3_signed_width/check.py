#!/usr/bin/env python3
"""Differential receipt for the four-state signed-width containment."""
from pathlib import Path
import os, signal, shutil, subprocess, tempfile, sys
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "harness/sv"))
from xcelium_probe import probe_xcelium

def run(args, cwd=ROOT):
    p = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = p.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, err = p.communicate()
        raise RuntimeError(f"{args[0]} timed out\n{out}{err}")
    if p.returncode:
        raise RuntimeError(f"{args[0]} exited {p.returncode}\n{out}{err}")
    return out

def testbench(top, parameter):
    return f'''module w3_tb;
  logic signed [7:0] s;
  wire [79:0] y;
  {top} {parameter} dut(.s(s), .y(y));
  initial begin
    s = 8'b10110101; #1 $display("ROW y=%h", y);
    s = 8'b01100101; #1 $display("ROW y=%h", y);
    $finish;
  end
endmodule
'''

def rows(out):
    return [line.split("=", 1)[1] for line in out.splitlines() if line.startswith("ROW ")]

def simulate(sim, source, parameter):
    with tempfile.TemporaryDirectory(prefix="sv-w3-width-") as td:
        td = Path(td)
        tb = td / "tb.sv"
        tb.write_text(testbench(source[:-3], parameter))
        src = str(HERE / source)
        if sim == "iverilog":
            exe = td / "sim"
            run(["iverilog", "-g2012", "-s", "w3_tb", "-o", str(exe), src, str(tb)], td)
            return rows(run(["vvp", str(exe)], td))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "w3_tb", src, str(tb)], td))

def main():
    for source in ("c01_same_ss.sv", "c01_same_ssp.sv"):
        env = HERE / (source + ".json")
        with tempfile.NamedTemporaryFile(suffix=".json") as tmp:
            run(["python3", "extractors/sv/extract.py", "--top", source[:-3], "-o", tmp.name, str(HERE / source)])
            if Path(tmp.name).read_bytes() != env.read_bytes():
                raise RuntimeError(f"stale envelope: {env}")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    if not shutil.which("iverilog"):
        raise RuntimeError("Icarus 13.0 is required")
    print(run(["iverilog", "-V"]).splitlines()[0])
    jobs = [("c01_same_ss.sv", "#(.W(8))", ["000000000000000000b5", "00000000000000000065"]),
            ("c01_same_ss.sv", "#(.W(40))", ["0000000000ffffffffb5", "00000000000000000065"]),
            ("c01_same_ss.sv", "#(.W(70))", ["003fffffffffffffffb5", "00000000000000000065"]),
            ("c01_same_ssp.sv", "#(.W(8))", ["000000000000000000b5", "00000000000000000065"]),
            ("c01_same_ssp.sv", "#(.W(40))", ["0000000000ffffffffb5", "00000000000000000065"]),
            ("c01_same_ssp.sv", "#(.W(70))", ["003fffffffffffffffb5", "00000000000000000065"])]
    sims = ["iverilog"]
    if shutil.which("xrun"):
        status, details = probe_xcelium(); print(details)
        if status == 0: sims.append("xrun")
        elif status != 77: raise RuntimeError("Xcelium readiness probe failed")
    for sim in sims:
        for source, param, expected in jobs:
            got = simulate(sim, source, param)
            if got != expected: raise RuntimeError(f"{sim} {source} {param}: {got} != {expected}")
            print(f"{sim}: {source} {param} {len(got)} rows MATCH oracle")
if __name__ == "__main__": main()
