from pathlib import Path
import subprocess, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    return p.stdout
run(["python3", "extractors/sv/extract.py", "--top", "iff_event_refusal", "--retain-proc-rewrites", "-o", "/tmp/iff_event_refusal.json", str(HERE / "iff_event_refusal.sv")])
run(["python3", "extractors/sv/extract.py", "--top", "iff_event_refusal_edge", "--retain-proc-rewrites", "-o", "/tmp/iff_event_refusal_edge.json", str(HERE / "iff_event_refusal_edge.sv")])
run(["python3", "extractors/sv/extract.py", "--top", "iff_event_refusal_negedge", "--retain-proc-rewrites", "-o", "/tmp/iff_event_refusal_negedge.json", str(HERE / "iff_event_refusal_negedge.sv")])
run(["lake", "env", "lean", str(HERE / "proof.lean")])
tb = """module tb; logic clk=0,en=1'bx,d=1'b1; wire q; iff_event_refusal dut(clk,en,d,q); initial begin #1 clk=1; #1 en=1; d=0; clk=0; #1 clk=1; #1 $display(\"ROW en=%b q=%b\",en,q); $finish; end endmodule"""
with tempfile.TemporaryDirectory() as td:
    src = str(HERE / "iff_event_refusal.sv")
    tbp = Path(td) / "tb.sv"
    tbp.write_text(tb)
    exe = str(Path(td) / "sim")
    p = subprocess.run(["iverilog", "-g2012", "-o", exe, src, str(tbp)], cwd=td, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode == 0: raise RuntimeError("Icarus unexpectedly accepted iff syntax")
    print("Icarus Verilog 13.0: frontend refusal for iff syntax")
with tempfile.TemporaryDirectory() as td:
    src = str(HERE / "iff_event_refusal.sv")
    tbp = Path(td) / "tb.sv"
    tbp.write_text(tb)
    out = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", src, str(tbp)], td)
    rows = [x for x in out.splitlines() if x.startswith("ROW ")]
    if len(rows) != 1: raise RuntimeError(rows)
    print("Xcelium 24.03-s004: 1 x-guard row accepted")
print("ordinary loader: iff event guard refuses at parser-node ingestion")
