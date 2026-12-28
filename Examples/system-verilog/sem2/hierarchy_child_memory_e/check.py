"""Refusal and source-oracle receipt for generated child output nets."""
from pathlib import Path
import shutil
import subprocess
import tempfile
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
        run(["python3", "extractors/sv/extract.py", "--top", "hierarchy_child_memory_e",
             "-o", generated.name, str(source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    text = envelope.read_text()
    if '"sv_kind": "PortSymbol:net-z"' not in text or '"text": "qgen"' not in text:
        raise RuntimeError("expected qgen PortSymbol:net-z refusal is absent")
    print("extractor: legal output wire retains named PortSymbol:net-z refusal")
    with tempfile.TemporaryDirectory(prefix="sv-child-memory-", dir="/dev/shm") as td:
        td = Path(td); tb = td / "tb.sv"; exe = td / "sim"
        tb.write_text('''module tb; logic clk; logic [7:0] d0,d1; logic [1:0] dgen; wire [7:0] q0,q1; wire [1:0] qgen; hierarchy_child_memory_e dut(.clk(clk),.d0(d0),.d1(d1),.dgen(dgen),.q0(q0),.q1(q1),.qgen(qgen)); initial begin clk=0; d0=0; d1=0; dgen=0; #1 $display("ROW %b %b %b",q0,q1,qgen); d0=8'hA5; d1=8'h5A; dgen=2'b01; clk=1; #1 $display("ROW %b %b %b",q0,q1,qgen); clk=0; d0=8'h5A; d1=8'hA5; dgen=2'b10; #1 $display("ROW %b %b %b",q0,q1,qgen); dgen=2'b11; clk=1; #1 $display("ROW %b %b %b",q0,q1,qgen); $finish; end endmodule''')
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(source), str(tb)], td)
        actual = [tuple(line.split()[1:]) for line in run(["vvp", str(exe)], td).splitlines() if line.startswith("ROW ")]
        if actual != expected:
            raise RuntimeError(f"Icarus Verilog 13.0 rows {actual!r} != {expected!r}")
    print("Icarus Verilog 13.0: source rows MATCH four expected rows")
    if shutil.which("xrun"):
        print("Xcelium 24.03-s004: no independent row claimed by this receipt")
    else:
        print("Xcelium 24.03-s004: no result claimed, xrun unavailable")
    print("canonical E: refusal row only; no E value is claimed")
if __name__ == "__main__": main()
