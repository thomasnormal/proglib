#!/usr/bin/env python3
"""Receipt for the faithful structured port-connection target wall."""
from pathlib import Path
import json
import os
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ENV = HERE / "port_connection_target_struct_array.sv.json"
EXPECTED = [["0", "0000"], ["1", "1111"], ["x", "xxxx"], ["z", "zzzz"]]
TB = r'''module tb; logic d; wire [3:0] y;
register_parent dut(.d(d),.y(y));
initial begin d=0;#1 $display("ROW %b %b",d,y); d=1;#1 $display("ROW %b %b",d,y);
d=1'bx;#1 $display("ROW %b %b",d,y); d=1'bz;#1 $display("ROW %b %b",d,y); $finish; end
endmodule'''
REFUSAL = "decl 'state': unrecoverable packed dimensions"


def run(cmd, cwd=ROOT, check=True):
    p = subprocess.run(cmd, cwd=cwd, check=False, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check and p.returncode:
        raise RuntimeError(f"{cmd}:\n{p.stdout}")
    return p


def main():
    source = HERE / "port_connection_target_struct_array.sv"
    subprocess.run(["python3", "extractors/sv/extract.py", "--top", "register_parent",
                    "-o", str(ENV), str(source.relative_to(ROOT))], cwd=ROOT, check=True)
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary", str(ENV)]).stdout
    rows = [json.loads(line) for line in census.splitlines()]
    refusal = [row for row in rows if row.get("construct") == "Instantiation:E:unsupported"]
    if len(refusal) != 1 or refusal[0].get("function") != "PDesign.instantiateE2" or refusal[0].get("message") != REFUSAL:
        raise RuntimeError(f"unexpected ordinary census: {rows}")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    oracle = run(["lake", "env", "lean", "--run", str(HERE / "oracle.lean")]).stdout
    if f"E REFUSAL {REFUSAL}" not in oracle:
        raise RuntimeError(f"unexpected E result: {oracle}")
    print(f"ordinary census and Lean: REFUSED {REFUSAL}")
    with tempfile.TemporaryDirectory(prefix="sv-port-target-icarus-") as work:
        Path(work, "tb.sv").write_text(TB)
        proc = run(["iverilog", "-g2012", "-s", "tb", "-o", str(Path(work) / "sim"),
                    str(source), str(Path(work) / "tb.sv")], cwd=work, check=False)
        if proc.returncode == 0:
            raise RuntimeError("Icarus unexpectedly accepted unpacked aggregate structs")
    print("Icarus Verilog 13.0: source refusal (unpacked structs unsupported)")
    with tempfile.TemporaryDirectory(prefix="sv-port-target-xcelium-") as work:
        tb = Path(work) / "tb.sv"
        tb.write_text(TB)
        proc = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                    str(source), str(tb)], cwd=work)
    actual = [line.split()[1:] for line in proc.stdout.splitlines() if line.startswith("ROW ")]
    if actual != EXPECTED:
        raise RuntimeError(f"Xcelium: {actual} != {EXPECTED}")
    print("Xcelium 24.03-s004: 4 x/z rows MATCH")


if __name__ == "__main__":
    main()
