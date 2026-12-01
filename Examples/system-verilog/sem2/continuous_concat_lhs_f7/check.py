#!/usr/bin/env python3
"""F7 ordinary-route and pinned-simulator receipt."""
from pathlib import Path
import subprocess
import tempfile
import re
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [
    ["101010111100", "1010", "10111100"],
    ["000000000000", "0000", "00000000"],
    ["xzz101010101", "xzz1", "01010101"],
]

def sim_rows(text):
    return [line.split() for line in text.splitlines() if len(line.split()) == 3 and re.fullmatch(r"[01xz]{12}", line.split()[0])]

def main():
    subprocess.run(["lake", "env", "lean", str(HERE / "agree.lean")], cwd=ROOT, check=True, timeout=180)
    tb = '''module tb; logic [11:0] i_word; wire [3:0] o_hi; wire [7:0] o_lo;
concat_lhs_demo dut(i_word,o_hi,o_lo);
task row(input logic [11:0] v); begin i_word=v; #1; $display("%b %b %b",i_word,o_hi,o_lo); end endtask
initial begin row(12'habc); row(12'h000); row(12'bxzz101010101); $finish; end endmodule
'''
    for sim in ("iverilog", "xrun"):
        with tempfile.TemporaryDirectory(prefix=f"sv-f7-{sim}-") as td:
            work = Path(td)
            tb_path = work / "tb.sv"
            tb_path.write_text(tb)
            source = HERE / "concat_lhs_demo.sv"
            if sim == "iverilog":
                exe = work / "sim"
                subprocess.run(["iverilog", "-g2012", "-o", str(exe), str(source), str(tb_path)], cwd=work, check=True, timeout=180)
                out = subprocess.run(["vvp", str(exe)], cwd=work, check=True, text=True, stdout=subprocess.PIPE, timeout=180).stdout
                version = "Icarus Verilog 13.0"
            else:
                out = subprocess.run(["/var/tmp/thomas-ahle/fleet2/bin/refsim", "-q", "-sv", "-timescale", "1ns/1ps", "-top", "tb", str(source), str(tb_path)], cwd=work, check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180).stdout
                version = "Xcelium 26.09-s001"
            got = sim_rows(out)
            if got != EXPECTED:
                raise RuntimeError(f"{version}: {got} != {EXPECTED}")
            print(f"{version}: 3 rows MATCH")
if __name__ == "__main__":
    main()
