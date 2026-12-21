#!/usr/bin/env python3
"""Differential receipt for generated localparam and race boundaries."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "generate_localparam_e.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")
EXPECTED = {
    1: [
        ["ROW", "N=1", "a=xxxxxxxx"],
        ["ROW", "N=1", "b=10100101"],
        ["ROW", "N=1", "c=10100101"],
        ["ROW", "N=1", "d=00111100"],
    ],
    2: [
        ["ROW", "N=2", "a=xxxxxxxx"],
        ["ROW", "N=2", "b=xxxxxxxx"],
        ["ROW", "N=2", "c=xxxxxxxx"],
        ["ROW", "N=2", "d=xxxxxxxx"],
    ],
}


def run(command, cwd=ROOT):
    process = subprocess.run(command, cwd=cwd, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             timeout=180, check=False)
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{process.stdout}")
    return process.stdout


def rows(output):
    return [line.split() for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "generate_localparam_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: LANES=1 and LANES=2 instantiate successfully after generated-name resolution")

    testbench = """module tb;
  localparam integer LANES = `LANES;
  logic clk;
  logic [7:0] data_in;
  wire [7:0] data_out;
  generate_localparam_e #(.LANES(LANES)) dut(
    .clk(clk), .data_in(data_in), .data_out(data_out));
  initial begin
    clk = 1'b0; data_in = 8'h00;
    #1 $display("ROW N=%0d a=%b", LANES, data_out);
    data_in = 8'ha5; clk = 1'b1;
    #1 $display("ROW N=%0d b=%b", LANES, data_out);
    clk = 1'b0;
    #1 $display("ROW N=%0d c=%b", LANES, data_out);
    data_in = 8'h3c; clk = 1'b1;
    #1 $display("ROW N=%0d d=%b", LANES, data_out);
    $finish;
  end
endmodule
"""
    source = str(SOURCE)
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: unavailable; no simulator result")
            continue
        actual = []
        for lanes in (1, 2):
            with tempfile.TemporaryDirectory(prefix="sv-generate-localparam-") as work:
                work = Path(work)
                tb = work / "tb.sv"
                tb.write_text(f"`define LANES {lanes}\n" + testbench)
                if simulator == "iverilog":
                    executable = work / "sim"
                    run(["iverilog", "-g2012", "-s", "tb", "-o",
                         str(executable), source, str(tb)], work)
                    output = run(["vvp", str(executable)], work)
                else:
                    output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                  "-top", "tb", source, str(tb)], work)
                actual.extend(rows(output))
        expected = EXPECTED[1] + EXPECTED[2]
        if actual != expected:
            raise RuntimeError(f"{simulator}: {actual} != {expected}")
        version = (run(["iverilog", "-V"] if simulator == "iverilog"
                       else ["xrun", "-version"]).splitlines()[0])
        print(f"{version}: 8 rows MATCH source")

    print("E: source rows are the value receipt for both admitted parameter points")


if __name__ == "__main__":
    main()
