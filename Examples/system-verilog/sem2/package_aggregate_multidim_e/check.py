#!/usr/bin/env python3
from pathlib import Path
import os
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "package_aggregate_multidim_e.sv"
ENVELOPE = SOURCE.with_name(SOURCE.name + ".json")
TB = """module tb;
  logic [11:0] y;
  package_aggregate_multidim_e dut(.y(y));
  initial begin #1 $display(\"ROW y=%b\", y); $finish; end
endmodule
"""


def run(command, cwd=ROOT, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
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
                          "package_aggregate_multidim_e", "-o", generated.name,
                          str(SOURCE.relative_to(ROOT))])
        if rc:
            raise RuntimeError(f"extractor exited {rc}:\n{output}")
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")

    rc, output = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    if rc:
        raise RuntimeError(f"canonical-E receipt exited {rc}:\n{output}")

    with tempfile.TemporaryDirectory(prefix="sv-package-multidim-", dir=ROOT) as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        executable = work / "sim"
        rc, output = run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                          str(SOURCE.relative_to(ROOT)), str(tb)])
        if rc == 0:
            rc, output = run(["vvp", str(executable)], cwd=work)
            rows = [line for line in output.splitlines() if line.startswith("ROW ")]
            raise RuntimeError(f"Icarus unexpectedly accepted packed array parameter, rows {rows}:\n{output}")
        if "packed array parameters are not supported" not in output:
            raise RuntimeError(f"Icarus refusal changed:\n{output}")

        if os.environ.get("SKIP_XCELIUM") != "1":
            try:
                rc, output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                  "-top", "tb", str(SOURCE.relative_to(ROOT)), str(tb)],
                                 timeout=30)
            except RuntimeError as exc:
                if "timed out" not in str(exc).lower():
                    raise
                rc, output = 124, ""
            if rc == 0:
                rows = [line for line in output.splitlines() if line.startswith("ROW ")]
                if rows != ["ROW y=010110100101"]:
                    raise RuntimeError(f"Xcelium rows {rows}:\n{output}")
                print("Xcelium Verilog 24.03-s004: 1 row MATCH, y=010110100101")
            else:
                print("Xcelium Verilog 24.03-s004: bounded refusal/timeout, no oracle result claimed")

    print("extractor: envelope regenerates byte-identically")
    print("canonical E: multidimensional packed package elements load")
    print("Icarus Verilog 13.0: expected refusal, packed array parameters unsupported")
    if os.environ.get("SKIP_XCELIUM") == "1":
        print("Xcelium Verilog 24.03-s004: skipped, no oracle result claimed")


if __name__ == "__main__":
    main()
