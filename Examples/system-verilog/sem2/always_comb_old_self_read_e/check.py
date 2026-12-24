#!/usr/bin/env python3
"""Receipt for a true always_comb read-before-write refusal."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "always_comb_old_self_read_e.sv"
ENVELOPE = SOURCE.with_name(SOURCE.name + ".json")
TB = """module tb;
  logic a, y;
  always_comb_old_self_read_e dut(.a(a), .y(y));
  initial begin
    a = 0; #1 $display("ROW 0 a=%b y=%b", a, y);
    a = 1; #1 $display("ROW 1 a=%b y=%b", a, y);
    a = 0; #1 $display("ROW 2 a=%b y=%b", a, y);
    $finish;
  end
endmodule
"""

def run(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        got = run(["python3", "extractors/sv/extract.py", "--top",
                   "always_comb_old_self_read_e", "-o", generated.name,
                   str(SOURCE.relative_to(ROOT))])
        if got.returncode or Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError(f"extractor mismatch:\n{got.stdout}")
    got = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    if got.returncode:
        raise RuntimeError(f"canonical-E receipt exited {got.returncode}:\n{got.stdout}")
    with tempfile.TemporaryDirectory(prefix="sv-always-comb-old-", dir=ROOT) as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        executable = work / "sim"
        got = run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                   str(SOURCE.relative_to(ROOT)), str(tb)])
        if got.returncode:
            raise RuntimeError(f"Icarus compile failed:\n{got.stdout}")
        got = run([str(executable)], cwd=work)
        rows = [line for line in got.stdout.splitlines() if line.startswith("ROW ")]
        expected = ["ROW 0 a=0 y=0", "ROW 1 a=1 y=0", "ROW 2 a=0 y=1"]
        if got.returncode or rows != expected:
            raise RuntimeError(f"Icarus rows {rows}:\n{got.stdout}")
    print("extractor: envelope regenerates byte-identically")
    print("canonical E: true read-before-write refuses with AlwaysComb:self-read")
    print("Icarus Verilog 13.0: 3 rows MATCH")
    print("Xcelium Verilog 24.03-s004: not run, no oracle result claimed")

if __name__ == "__main__":
    main()
