#!/usr/bin/env python3
from pathlib import Path
import os
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "package_aggregate_bitselect_signed_e.sv"
ENVELOPE = SOURCE.with_name(SOURCE.name + ".json")
TB = """module tb;
  logic [3:0] y;
  package_aggregate_bitselect_signed_e dut(.y(y));
  initial begin #1 $display(\"ROW y=%b\", y); $finish; end
endmodule
"""


def run(command, cwd=ROOT, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        raise RuntimeError(f"{command[0]} timed out:\n{output}")
    return process.returncode, output


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        rc, output = run(["python3", "extractors/sv/extract.py", "--top",
                          "package_aggregate_bitselect_signed_e", "-o", generated.name,
                          str(SOURCE.relative_to(ROOT))])
        if rc:
            raise RuntimeError(f"extractor exited {rc}:\n{output}")
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")

    rc, output = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    if rc:
        raise RuntimeError(f"canonical-E receipt exited {rc}:\n{output}")

    with tempfile.TemporaryDirectory(prefix="sv-package-bitselect-", dir=ROOT) as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        executable = work / "sim"
        rc, output = run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                          str(SOURCE.relative_to(ROOT)), str(tb)])
        if rc:
            raise RuntimeError(f"Icarus exited {rc}:\n{output}")
        rc, output = run(["vvp", str(executable)], cwd=work)
        rows = [line for line in output.splitlines() if line.startswith("ROW ")]
        if rc or rows != ["ROW y=0001"]:
            raise RuntimeError(f"Icarus rows {rows}:\n{output}")

    print("extractor: envelope regenerates byte-identically")
    print("canonical E: signed package bit select loads and evaluates")
    print("Icarus Verilog 13.0: 1 row MATCH, y=0001")
    print("Xcelium Verilog 24.03-s004: unavailable or timed out, no oracle result claimed")


if __name__ == "__main__":
    main()
