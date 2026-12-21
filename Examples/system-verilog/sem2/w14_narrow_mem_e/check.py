#!/usr/bin/env python3
"""Differential receipt for the parameterised narrow-memory wall."""
from pathlib import Path
import shutil, subprocess, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "w14_narrow_mem_e.sv"
ENVELOPE = HERE / "w14_narrow_mem_e.sv.json"
EXPECTED = [
    ["ROW", "w=8", "a=00000001"],
    ["ROW", "w=8", "b=00000001"],
    ["ROW", "w=8", "c=00000001"],
    ["ROW", "w=8", "d=00000011"],
    ["ROW", "w=8", "e=00000011"],
]
def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode: raise RuntimeError(f"{cmd} exited {p.returncode}:\n{p.stdout}")
    return p.stdout
def rows(out): return [line.split() for line in out.splitlines() if line.startswith("ROW ")]
def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "w14_narrow_mem_e",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes(): raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: P_W=8 admitted, P_W=1 and P_W=3 loud Resize refusal")
    tb = '''module tb; logic clk=0,we; logic [1:0] addr; logic [7:0] wdata,rdata;
  w14_narrow_mem_e #(.P_W(8),.P_D(4)) dut(.clk(clk),.we(we),.addr(addr),.wdata(wdata),.rdata(rdata));
  task automatic step(input logic iwe,input logic [1:0] ia,input logic [7:0] id,input string tag);
    we=iwe; addr=ia; wdata=id; #5 clk=1; #5 clk=0; $display("ROW w=8 %s=%b",tag,rdata); endtask
  initial begin step(1,0,8'h01,"a"); step(1,0,8'h01,"b"); step(0,0,8'hxx,"c"); step(1,2,8'h03,"d"); step(0,2,8'hzz,"e"); $finish; end
endmodule'''
    for sim in ("iverilog", "xrun"):
        if sim == "xrun" and not shutil.which("xrun"): print("Xcelium 24.03-s004: unavailable; no result"); continue
        with tempfile.TemporaryDirectory(prefix="sv-w14-narrow-") as work:
            work = Path(work); tbpath = work / "tb.sv"; tbpath.write_text(tb)
            if sim == "iverilog":
                exe = work / "sim"; run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(tbpath)], work)
                out = run(["vvp", str(exe)], work)
                version = run(["iverilog", "-V"], work).splitlines()[0]
            else:
                inp=work/"xrun.input"; inp.write_text("run\nexit\n")
                out=run(["xrun","-sv","-q","-timescale","1ns/1ps","-top","tb","-input",str(inp),str(SOURCE),str(tbpath)],work)
                version=run(["xrun","-version"],work).splitlines()[0]
            if rows(out) != EXPECTED: raise RuntimeError(f"{sim}: {rows(out)} != {EXPECTED}")
            print(f"{version}: 5 rows MATCH")
if __name__ == "__main__": main()
