#!/usr/bin/env python3
"""Receipt for the declared-signal $bits declaration-width wall."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "declared_signal_bits_e.sv"
ENVELOPE = SOURCE.with_name(SOURCE.name + ".json")
EXPECTED = [
    ["00000000", "00000000"],
    ["01010101", "01010101"],
    ["11111111", "11111111"],
    ["xxxxxxxx", "xxxxxxxx"],
    ["zzzzzzzz", "zzzzzzzz"],
]
TB = """module tb;
  logic [7:0] signal_value;
  wire [7:0] result;
  declared_signal_bits_e dut(.signal_value(signal_value), .result(result));
  initial begin
    signal_value=8'h00; #1 $display("ROW %b %b", signal_value, result);
    signal_value=8'h55; #1 $display("ROW %b %b", signal_value, result);
    signal_value=8'hff; #1 $display("ROW %b %b", signal_value, result);
    signal_value=8'hxx; #1 $display("ROW %b %b", signal_value, result);
    signal_value=8'hzz; #1 $display("ROW %b %b", signal_value, result);
    $finish;
  end
endmodule
"""


def run(command, cwd=ROOT, timeout=180):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "declared_signal_bits_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: declared-signal $bits envelope regenerates byte-identically")
    print("Lean: source-shaped $bits(Ident) is admitted by canonical E")

    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
            continue
        with tempfile.TemporaryDirectory(prefix="sv-declared-bits-") as work:
            tb = Path(work) / "tb.sv"
            tb.write_text(TB)
            if simulator == "iverilog":
                exe = Path(work) / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], work)
                output = run(["vvp", str(exe)], work)
                version = "Icarus Verilog 13.0"
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                              "-top", "tb", str(SOURCE), str(tb)], work)
                version = "Xcelium 24.03-s004"
        actual = rows(output)
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: five source rows MATCH")


if __name__ == "__main__":
    main()
