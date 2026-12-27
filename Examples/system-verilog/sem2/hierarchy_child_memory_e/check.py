"""Differential receipt for separate and generated child memories."""
from pathlib import Path
import subprocess, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
source = HERE / "hierarchy_child_memory_e.sv"
envelope = source.with_suffix(source.suffix + ".json")
expected = [
    ("xxxxxxxx", "xxxxxxxx", "xx"),
    ("10100101", "01011010", "01"),
    ("10100101", "01011010", "01"),
    ("01011010", "10100101", "11"),
]
def run(cmd, cwd=ROOT):
    return subprocess.run(cmd, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout
def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir="/dev/shm") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "hierarchy_child_memory_e", "-o", generated.name, str(source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    with tempfile.TemporaryDirectory(prefix="sv-child-memory-", dir="/dev/shm") as td:
        td = Path(td); tb = td / "tb.sv"; exe = td / "sim"
        tb.write_text('''module tb; logic clk; logic [7:0] d0,d1,q0,q1; logic [1:0] dgen,qgen; hierarchy_child_memory_e dut(.clk(clk),.d0(d0),.d1(d1),.dgen(dgen),.q0(q0),.q1(q1),.qgen(qgen)); initial begin clk=0; d0=0; d1=0; dgen=0; #1 $display("ROW %b %b %b",q0,q1,qgen); d0=8'hA5; d1=8'h5A; dgen=2'b01; clk=1; #1 $display("ROW %b %b %b",q0,q1,qgen); clk=0; d0=8'h5A; d1=8'hA5; dgen=2'b10; #1 $display("ROW %b %b %b",q0,q1,qgen); dgen=2'b11; clk=1; #1 $display("ROW %b %b %b",q0,q1,qgen); $finish; end endmodule''')
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(source), str(tb)], td)
        actual = [tuple(line.split()[1:]) for line in run(["vvp", str(exe)], td).splitlines() if line.startswith("ROW ")]
        if actual != expected: raise RuntimeError(f"Icarus rows {actual!r} != {expected!r}")
    canonical = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    lines = canonical.splitlines()
    rows = [tuple(lines[i:i+3]) for i in range(0, len(lines), 3) if i + 2 < len(lines)]
    if rows != expected: raise RuntimeError(f"canonical rows {rows!r} != {expected!r}\n{canonical}")
    print("extractor: child-memory envelope regenerates byte-identically")
    print("canonical E and Icarus: separate and generated child-memory rows MATCH")
if __name__ == "__main__": main()
