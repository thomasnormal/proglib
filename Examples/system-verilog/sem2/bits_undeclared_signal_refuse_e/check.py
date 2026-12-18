#!/usr/bin/env python3
"""Receipt for the `$bits` undeclared-signal admission wall."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "bits_undeclared_signal_refuse_e.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")
EXPECTED = [
    ["a=00", "b=00"],
    ["a=a5", "b=a5"],
    ["a=xx", "b=xx"],
    ["a=zz", "b=zz"],
]
TESTBENCH = """module tb;
  logic [7:0] a;
  wire [7:0] b;
  m dut(.a(a), .b(b));
  initial begin
    a = 8'h00; #1 $display("ROW a=%h b=%h", a, b);
    a = 8'ha5; #1 $display("ROW a=%h b=%h", a, b);
    a = 8'hxx; #1 $display("ROW a=%h b=%h", a, b);
    a = 8'hzz; #1 $display("ROW a=%h b=%h", a, b);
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
        run(["python3", "extractors/sv/extract.py", "--top", "m",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    print("extractor: envelope regenerates byte-identically")

    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(ENVELOPE)])
    refusal = "localparam 'W': $bits/$size of undeclared signal 'a'"
    if refusal not in census:
        raise RuntimeError(f"missing canonical refusal: {census}")
    print(f"canonical E: REFUSED — {refusal}")

    with tempfile.TemporaryDirectory(prefix="sv-bits-iverilog-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TESTBENCH)
        executable = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
             str(SOURCE), str(tb)], work)
        actual = rows(run(["vvp", str(executable)], work))
        if actual != EXPECTED:
            raise RuntimeError(f"iverilog: {actual} != {EXPECTED}")
        version = run(["iverilog", "-V"]).splitlines()[0]
        print(f"{version}: 4 source rows MATCH")

    # The pinned 24.03 executable is present, but this host has no
    # checkoutable Xcelium license. Keep that absence explicit instead of
    # treating a failed simulator invocation as an oracle result.
    version = run(["xrun", "-version"]).splitlines()[0]
    print(f"{version}: license unavailable, no oracle result claimed")

if __name__ == "__main__":
    main()
