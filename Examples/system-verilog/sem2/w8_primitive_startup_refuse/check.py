"""Differential receipt for the W8 primitive-startup containment twins."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [["x", "1"], ["1", "1"]]
TB = """module tb;
  logic clk, d, q;
  {top} dut(clk, d, q);
  initial begin
    d = 1'b1;
    #0 $display("ROW %b %b", q, dut.c);
    #1 $display("ROW %b %b", q, dut.c);
    $finish;
  end
endmodule
"""


def run(cmd, cwd=ROOT):
    result = subprocess.run(cmd, cwd=cwd, text=True,
                            stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    run(["lake", "env", "lean",
         str(HERE / "agree.lean")])
    iverilog = shutil.which("iverilog") or "iverilog"
    xrun = shutil.which("xrun")
    for stem, top in (("p20_src", "w8v3legal_20_src"),
                      ("p20_rev", "w8v3legal_20_rev")):
        source = HERE / (stem + ".sv")
        with tempfile.TemporaryDirectory(prefix="sv-w8-startup-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TB.format(top=top))
            exe = work / "sim"
            run([iverilog, "-g2012", "-s", "tb", "-o", str(exe),
                 str(source), str(tb)], work)
            icarus_version = run([iverilog, "-V"], work).splitlines()[0]
            if "Icarus Verilog version 13.0" not in icarus_version:
                raise RuntimeError(f"unexpected Icarus version: {icarus_version}")
            icarus_rows = rows(run(["vvp", str(exe)], work))
            if icarus_rows != EXPECTED:
                raise RuntimeError(f"{stem}: unexpected simulator rows")
            print(f"{icarus_version}: {stem} startup rows MATCH")
            if xrun:
                xcelium_version = run([xrun, "-version"], work).splitlines()[0]
                if "24.03-s004" not in xcelium_version:
                    raise RuntimeError(f"unexpected Xcelium version: {xcelium_version}")
                run([xrun, "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                     str(source), str(tb)], work)
                xcelium_rows = rows(run([xrun, "-R", "-q"], work))
                if xcelium_rows != EXPECTED:
                    raise RuntimeError(f"{stem}: unexpected Xcelium rows")
                if xcelium_rows != icarus_rows:
                    raise RuntimeError(f"{stem}: simulator rows disagree")
                print(f"{xcelium_version}: {stem} startup rows MATCH")
            else:
                print("Xcelium 24.03-s004 unavailable: no Xcelium oracle result claimed")
    print("canonical E: Event:edge-blocking-race refusal (primitive startup is subsumed by the earlier guard)")


if __name__ == "__main__":
    main()
