"""Differential receipt for generated child output packed slices."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
source = HERE / "generated_instance_output_descending_e.sv"
envelope = source.with_suffix(source.suffix + ".json")
EXPECTED = [
    ("0000", "000000", "0000", "000000", "0000", "000000"),
    ("1010", "101010", "1010", "101010", "1010", "101010"),
    ("1111", "111111", "1111", "111111", "1111", "111111"),
]


def run(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def rows(output):
    return [tuple(line.split()[1:]) for line in output.splitlines()
            if line.startswith("ROW ")]


TB = """module tb;
  logic [7:0] a;
  wire [3:0] y_desc2, y_up2, y_range2;
  wire [5:0] y_desc3, y_up3, y_range3;
  generated_instance_output_descending_e dut(.a(a), .y_desc2(y_desc2),
    .y_desc3(y_desc3), .y_up2(y_up2), .y_up3(y_up3),
    .y_range2(y_range2), .y_range3(y_range3));
  initial begin
    a = 8'b00000000; #1 $display("ROW %b %b %b %b %b %b", y_desc2, y_desc3, y_up2, y_up3, y_range2, y_range3);
    a = 8'b10101010; #1 $display("ROW %b %b %b %b %b %b", y_desc2, y_desc3, y_up2, y_up3, y_range2, y_range3);
    a = 8'b11111111; #1 $display("ROW %b %b %b %b %b %b", y_desc2, y_desc3, y_up2, y_up3, y_range2, y_range3);
    $finish;
  end
endmodule
"""


def main():
    assert source.exists() and envelope.exists()
    with tempfile.NamedTemporaryFile(suffix=".json", dir="/dev/shm") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "generated_instance_output_descending_e", "-o", generated.name,
             str(source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    with tempfile.TemporaryDirectory(prefix="sv-generated-slices-", dir="/dev/shm") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(source), str(tb)], work)
        actual = rows(run(["vvp", str(exe)], work))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus rows {actual!r} != {EXPECTED!r}")
    canonical = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    canonical_rows = [tuple(line.split()) for line in canonical.splitlines()
                      if len(line.split()) == 6 and
                      all(set(word) <= set("01xz") for word in line.split())]
    if canonical_rows != EXPECTED:
        raise RuntimeError(f"canonical-E rows {canonical_rows!r} != {EXPECTED!r}\n{canonical}")
    print("extractor: generated child slice envelope regenerates byte-identically")
    print("canonical E: +:, -:, and constant range rows MATCH for N=2 and N=3")
    print("Icarus: generated child slice rows MATCH")


if __name__ == "__main__":
    main()
