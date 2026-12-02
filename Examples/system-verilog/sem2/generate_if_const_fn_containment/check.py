#!/usr/bin/env python3
"""Differential receipt for the constant-function guard containment."""
from pathlib import Path
import json
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ENV = HERE / "generate_if_const_fn_containment.sv.json"

subprocess.run(["lake", "env", "lean", str(HERE / "agree.lean")],
               cwd=ROOT, check=True, timeout=180)
tb = """module tb; logic [7:0] a; logic [7:0] y;
  generate_if_const_fn_containment dut(.a(a), .y(y));
  initial begin a = 8'hB5; #1 $display("ROW %b", y); $finish; end
endmodule
"""
for simulator in ("iverilog", "xrun"):
    with tempfile.TemporaryDirectory(prefix="sv-generate-call-containment-") as td:
        td = Path(td)
        tb_path = td / "tb.sv"
        tb_path.write_text(tb)
        if simulator == "iverilog":
            exe = td / "sim"
            subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                            str(HERE / "generate_if_const_fn_containment.sv"),
                            str(tb_path)], cwd=td, check=True)
            output = subprocess.run(["vvp", str(exe)], cwd=td, check=True,
                                    text=True, stdout=subprocess.PIPE).stdout
        else:
            output = subprocess.run(["xrun", "-sv", "-q", "-timescale",
                                     "1ns/1ps", "-top", "tb",
                                     str(HERE / "generate_if_const_fn_containment.sv"),
                                     str(tb_path)], cwd=td, check=True,
                                    text=True, stdout=subprocess.PIPE).stdout
        rows = [line.split()[1:] for line in output.splitlines()
                if line.startswith("ROW ")]
        if rows != [["00010000"]]:
            raise SystemExit(f"{simulator}: {rows} != [['00010000']]")
        print(f"{simulator}: 1 row MATCH y=00010000")
print("ordinary routes: named refusal on run2, canonical E, and memory E")
