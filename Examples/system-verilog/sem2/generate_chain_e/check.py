#!/usr/bin/env python3
"""Differential receipt for a package-localparam generate-if guard."""

from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "generate_chain_e.sv"
ENVELOPE = HERE / "generate_chain_e.sv.json"


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180, check=False)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def simulator_rows(simulator):
    testbench = r'''module tb;
  logic a;
  wire y;
  generate_chain_e dut(.a(a), .y(y));
  initial begin
    a = 1'b0;
    #1 $display("ROW a=%b y=%b", a, y);
    a = 1'b1;
    #1 $display("ROW a=%b y=%b", a, y);
    $finish;
  end
endmodule
'''
    with tempfile.TemporaryDirectory(prefix="sv-generate-chain-") as work:
        work = Path(work)
        tb_path = work / "tb.sv"
        tb_path.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb_path)], cwd=work)
            output = run(["vvp", str(exe)], cwd=work)
        else:
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb_path)], cwd=work)
    rows = [line for line in output.splitlines() if line.startswith("ROW ")]
    expected = ["ROW a=0 y=0", "ROW a=1 y=1"]
    if rows != expected:
        raise RuntimeError(f"{simulator}: {rows} != {expected}")
    return rows


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "generate_chain_e",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: package-localparam constant-function generate guard is a loud refusal")
    print(f"Icarus Verilog: {simulator_rows('iverilog')} MATCH")
    print(f"Xcelium 24.03-s004: {simulator_rows('xcelium')} MATCH")


if __name__ == "__main__":
    main()
