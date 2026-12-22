#!/usr/bin/env python3
"""Differential receipt for a module-member output route refusal."""
from pathlib import Path
import shutil, subprocess, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "module_member_output_route_refuse.sv"
ENVELOPE = HERE / "module_member_output_route_refuse.sv.json"
EXPECTED = [["i=0000", "o=0000"], ["i=1010", "o=1010"], ["i=xxxx", "o=xxxx"], ["i=zzzz", "o=zzzz"]]
TB = """module tb; logic [3:0] i; wire [3:0] o_data; packed_out_t o; assign o_data=o.data; module_member_output_route_refuse dut(.i(i), .o(o)); initial begin
 i=4'b0000; #1 $display(\"ROW i=%b o=%b\",i,o.data); i=4'b1010; #1 $display(\"ROW i=%b o=%b\",i,o.data); i=4'bxxxx; #1 $display(\"ROW i=%b o=%b\",i,o.data); i=4'bzzzz; #1 $display(\"ROW i=%b o=%b\",i,o.data); $finish; end endmodule
"""
def run(cmd, cwd=ROOT):
 r=subprocess.run(cmd,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
 if r.returncode: raise RuntimeError(f"{cmd} exited {r.returncode}\n{r.stdout}")
 return r.stdout
def rows(out): return [line.split()[1:] for line in out.splitlines() if line.startswith("ROW ")]
def main():
 with tempfile.NamedTemporaryFile(suffix=".json",dir=__import__('os').environ.get("TMPDIR")) as generated:
  run(["python3","extractors/sv/extract.py","--top","module_member_output_route_refuse","-o",generated.name,str(SOURCE.relative_to(ROOT))])
  if Path(generated.name).read_bytes()!=ENVELOPE.read_bytes(): raise RuntimeError("stale envelope")
 run(["lake","env","lean",str(HERE/"agree.lean")]); print("canonical E: exact module-member route refusal")
 for sim in ["iverilog"]+(["xrun"] if shutil.which("xrun") else []):
  with tempfile.TemporaryDirectory(prefix="sv-module-member-route-",dir=__import__('os').environ.get("TMPDIR")) as work:
   work=Path(work); tb=work/"tb.sv"; tb.write_text(TB)
   if sim=="iverilog":
    exe=work/"sim"; run(["iverilog","-g2012","-s","tb","-o",str(exe),str(SOURCE),str(tb)],work); actual=rows(run(["vvp",str(exe)],work)); version=run(["iverilog","-V"]).splitlines()[0]
   else:
    actual=rows(run(["xrun","-sv","-q","-timescale","1ns/1ps","-top","tb",str(SOURCE),str(tb)],work)); version=run(["xrun","-version"]).splitlines()[0]
  if actual!=EXPECTED: raise RuntimeError(f"{sim}: {actual} != {EXPECTED}")
  print(f"{version}: {len(actual)} rows MATCH")
if __name__=="__main__": main()
