#!/usr/bin/env python3
"""Receipt for a named signal-dependent static-initializer refusal."""
from pathlib import Path
import subprocess
import tempfile
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "nonliteral_initializer_refuse.sv"
ENVELOPE = HERE / "nonliteral_initializer_refuse.sv.json"
EXPECTED = [["zero", "q=0x"], ["one", "q=0x"],
            ["x", "q=0x"], ["z", "q=0x"]]

def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "nonliteral_initializer_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(ENVELOPE)])
    if "Initializer:signal-dependent" not in census:
        raise RuntimeError(census)
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: named signal-dependent initializer refusal")
    tb = """module tb; logic a; wire [1:0] q;
      nonliteral_initializer_refuse d(.a(a), .q(q));
      initial begin
        a=1'b0; #1 $display("ROW zero q=%b", q);
        a=1'b1; #1 $display("ROW one q=%b", q);
        a=1'bx; #1 $display("ROW x q=%b", q);
        a=1'bz; #1 $display("ROW z q=%b", q);
        $finish;
      end
    endmodule
    """
    def rows(output):
        return [line.split()[1:] for line in output.splitlines()
                if line.startswith("ROW ")]
    with tempfile.TemporaryDirectory(prefix="sv-nonliteral-init-") as work:
        work = Path(work)
        tb_path = work / "tb.sv"
        tb_path.write_text(tb)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(tb_path)], work)
        if rows(run(["vvp", str(exe)], work)) != EXPECTED:
            raise RuntimeError("Icarus row mismatch")
    print("Icarus Verilog 13.0: 4 source rows MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-nonliteral-init-xcelium-") as work:
            work = Path(work)
            tb_path = work / "tb.sv"
            tb_path.write_text(tb)
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb_path)], work)
        if rows(output) != EXPECTED:
            raise RuntimeError("Xcelium row mismatch")
        print("Xcelium 24.03-s004: 4 source rows MATCH")
    else:
        print("Xcelium 24.03-s004: no result (binary unavailable)")

if __name__ == "__main__":
    main()
