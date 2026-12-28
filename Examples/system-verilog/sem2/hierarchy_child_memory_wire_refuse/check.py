"""The generated child-output wire remains a named loader refusal."""
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
source = HERE / "hierarchy_child_memory_wire_refuse.sv"
envelope = source.with_suffix(source.suffix + ".json")
expected = [
    ("xxxxxxxx", "xxxxxxxx", "xx"),
    ("10100101", "01011010", "01"),
    ("10100101", "01011010", "01"),
    ("01011010", "10100101", "11"),
]


def run(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir="/dev/shm") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "hierarchy_child_memory_wire_refuse", "-o", generated.name,
             str(source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    design = json.loads(envelope.read_text())
    unsupported = []

    def walk(value):
        if isinstance(value, dict):
            if value.get("kind") == "Unsupported":
                unsupported.append(value)
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)

    walk(design)
    if not any(node.get("sv_kind") == "PortSymbol:net-z"
               for node in unsupported):
        raise RuntimeError("wire child-output boundary lost its named refusal")
    with tempfile.TemporaryDirectory(prefix="sv-child-memory-wire-", dir="/dev/shm") as td:
        td = Path(td)
        tb = td / "tb.sv"
        exe = td / "sim"
        tb.write_text('''module tb; logic clk; logic [7:0] d0,d1,q0,q1; logic [1:0] dgen,qgen; hierarchy_child_memory_wire_refuse dut(.clk(clk),.d0(d0),.d1(d1),.dgen(dgen),.q0(q0),.q1(q1),.qgen(qgen)); initial begin clk=0; d0=0; d1=0; dgen=0; #1 $display("ROW %b %b %b",q0,q1,qgen); d0=8'hA5; d1=8'h5A; dgen=2'b01; clk=1; #1 $display("ROW %b %b %b",q0,q1,qgen); clk=0; d0=8'h5A; d1=8'hA5; dgen=2'b10; #1 $display("ROW %b %b %b",q0,q1,qgen); dgen=2'b11; clk=1; #1 $display("ROW %b %b %b",q0,q1,qgen); $finish; end endmodule''')
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(source), str(tb)], td)
        actual = [tuple(line.split()[1:]) for line in run(["vvp", str(exe)], td).splitlines()
                  if line.startswith("ROW ")]
        if actual != expected:
            raise RuntimeError(f"Icarus rows {actual!r} != {expected!r}")
    print("extractor: wire child-output boundary retains PortSymbol:net-z")
    print("Icarus: legal design rows are", expected)
    print("canonical loader: refusal is intentional until generated net-element drivers are admitted")


if __name__ == "__main__":
    main()
