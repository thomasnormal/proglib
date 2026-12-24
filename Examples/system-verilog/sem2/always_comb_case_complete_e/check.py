#!/usr/bin/env python3
"""Receipt for flow-sensitive always_comb case writes."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "always_comb_case_complete_e.sv"
ENVELOPE = SOURCE.with_name(SOURCE.name + ".json")
TB = '''module tb;
  logic [1:0] s;
  logic [3:0] a, b, c, y;
  always_comb_case_complete_e dut(.s(s), .a(a), .b(b), .c(c), .y(y));
  initial begin
    s = 0; a = 1; b = 2; c = 3; #1 $display("ROW 0 y=%b", y);
    s = 1; a = 4; b = 5; c = 6; #1 $display("ROW 1 y=%b", y);
    s = 3; a = 7; b = 8; c = 9; #1 $display("ROW 2 y=%b", y);
    s = 2'bx1; a = 4'bx001; b = 4'bz010; c = 4'b1010; #1 $display("ROW 3 y=%b", y);
    $finish;
  end
endmodule
'''

def run(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        got = run(["python3", "extractors/sv/extract.py", "--top",
                   "always_comb_case_complete_e", "-o", generated.name,
                   str(SOURCE.relative_to(ROOT))])
        if got.returncode or Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError(f"extractor mismatch:\n{got.stdout}")
    got = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    if got.returncode:
        raise RuntimeError(f"canonical-E receipt exited {got.returncode}:\n{got.stdout}")
    with tempfile.TemporaryDirectory(prefix="sv-always-comb-case-", dir=ROOT) as work:
        executable = Path(work) / "sim"
        Path(work, "tb.sv").write_text(TB)
        got = run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                   str(SOURCE.relative_to(ROOT)), str(Path(work) / "tb.sv")], cwd=ROOT)
        if got.returncode:
            raise RuntimeError(f"Icarus compile failed:\n{got.stdout}")
        got = run([str(executable)], cwd=work)
        rows = [line for line in got.stdout.splitlines() if line.startswith("ROW ")]
        expected = ["ROW 0 y=0001", "ROW 1 y=0101", "ROW 2 y=1001", "ROW 3 y=1010"]
        if got.returncode or rows != expected:
            raise RuntimeError(f"Icarus rows {rows}:\n{got.stdout}")
    print("extractor: envelope regenerates byte-identically")
    print("canonical E: complete case writes admit and partial writes refuse")
    print("Icarus Verilog 13.0: 4 rows MATCH")
    print("Xcelium Verilog 24.03-s004: not run, no oracle result claimed")

if __name__ == "__main__":
    main()
