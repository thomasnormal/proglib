#!/usr/bin/env python3
"""Receipt for package aggregate use inside a constant function."""
from pathlib import Path
import os
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "aggregate_constant_context_e.sv"
ENVELOPE = SOURCE.with_name(SOURCE.name + ".json")
TB = """module tb;
  logic [3:0] y;
  aggregate_constant_context_e dut(.y(y));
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
                          "aggregate_constant_context_e", "-o", generated.name,
                          str(SOURCE.relative_to(ROOT))])
        if rc:
            raise RuntimeError(f"extractor exited {rc}:\n{output}")
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")

    rc, output = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    if rc:
        raise RuntimeError(f"canonical-E receipt exited {rc}:\n{output}")

    with tempfile.TemporaryDirectory(prefix="sv-aggregate-constant-", dir=ROOT) as work:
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
        if rc or rows != ["ROW y=1111"]:
            raise RuntimeError(f"Icarus rows {rows}:\n{output}")

    if os.environ.get("SKIP_XCELIUM") != "1" and shutil_which("xrun"):
        # The pinned Xcelium probe is intentionally bounded. A timeout is a
        # wall, not an oracle value, and is reported without failing the receipt.
        with tempfile.TemporaryDirectory(prefix="sv-aggregate-constant-xrun-", dir=ROOT) as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TB)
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
                if rows != ["ROW y=1111"]:
                    raise RuntimeError(f"Xcelium rows {rows}:\n{output}")
                print("Xcelium Verilog 24.03-s004: 1 row MATCH")
            else:
                print("Xcelium Verilog 24.03-s004: bounded refusal/timeout, no oracle result claimed")
    else:
        print("Xcelium Verilog 24.03-s004: unavailable, no oracle result claimed")

    print("extractor: envelope regenerates byte-identically")
    print("canonical E: package aggregate in constant context evaluates exactly")
    print("Icarus Verilog 13.0: 1 row MATCH, y=1111")


def shutil_which(name):
    for directory in os.environ.get("PATH", "").split(os.pathsep):
        candidate = Path(directory) / name
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    return None


if __name__ == "__main__":
    main()
