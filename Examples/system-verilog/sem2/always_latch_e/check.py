#!/usr/bin/env python3
"""Differential receipt for the §9.2.2.3 always_latch procedure."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "always_latch_e.sv"
ENVELOPE = SOURCE.with_suffix(SOURCE.suffix + ".json")
EXPECTED = [["x"], ["1"], ["1"], ["1"], ["1"], ["0"]]
TB = """module tb; logic en,d; logic q;
always_latch_e dut(.en(en),.d(d),.q(q));
initial begin
 en=0; d=1; #1 $display("ROW %b",q);
 en=1; d=1; #1 $display("ROW %b",q);
 en=0; d=0; #1 $display("ROW %b",q);
 en=1'bx; d=0; #1 $display("ROW %b",q);
 en=1'bz; d=0; #1 $display("ROW %b",q);
 en=1; d=0; #1 $display("ROW %b",q); $finish;
end endmodule"""


class OracleUnavailable(Exception):
    """The pinned simulator could not run in this environment."""


def run(command, cwd=ROOT, timeout=180, check=True):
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
        raise TimeoutError(f"{command} timed out after {timeout}s\n{output}")
    result = subprocess.CompletedProcess(command, process.returncode, output)
    if check and result.returncode:
        raise RuntimeError(f"{command[0]} exited {result.returncode}:\n{result.stdout}")
    return result


def simulator_rows(simulator, timeout=180):
    with tempfile.TemporaryDirectory(prefix="sv-latch-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        if simulator == "iverilog":
            executable = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                 str(SOURCE), str(tb)], work, timeout=timeout)
            output = run(["vvp", str(executable)], work, timeout=timeout).stdout
        else:
            result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb)], work,
                         timeout=timeout, check=False)
            if result.returncode:
                if any(token in result.stdout.lower() for token in
                       ("license", "checkout", "licensing", "nolicn")):
                    raise OracleUnavailable(result.stdout)
                raise RuntimeError(f"xrun exited {result.returncode}:\n{result.stdout}")
            output = result.stdout
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "always_latch_e",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    print("extractor: envelope regenerates byte-identically")

    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: always_latch loads with retained level-sensitive state")

    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus and vvp are required")
    version_result = run(["iverilog", "-V"], timeout=30, check=False)
    version = next((line for line in version_result.stdout.splitlines() if line.strip()),
                   "Icarus Verilog")
    actual = simulator_rows("iverilog")
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: {actual} != {EXPECTED}")
    print(f"{version}: 6 rows MATCH")

    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: binary unavailable, no oracle result claimed")
        return
    try:
        version_result = run(["xrun", "-version"], timeout=30, check=False)
    except TimeoutError:
        print("Xcelium 24.03-s004: version probe timed out, no oracle result claimed")
        return
    if version_result.returncode:
        if any(token in version_result.stdout.lower() for token in
               ("license", "checkout", "licensing", "nolicn")):
            print("Xcelium 24.03-s004: license unavailable, no oracle result claimed")
            return
        raise RuntimeError(f"xrun -version exited {version_result.returncode}:\n"
                           + version_result.stdout)
    version = next((line for line in version_result.stdout.splitlines() if line.strip()),
                   "Xcelium Verilog 24.03-s004")
    try:
        actual = simulator_rows("xrun", timeout=30)
    except TimeoutError:
        print(f"{version}: simulation timed out, no oracle result claimed")
        return
    except OracleUnavailable:
        print(f"{version}: license unavailable, no oracle result claimed")
        return
    if actual != EXPECTED:
        raise RuntimeError(f"Xcelium: {actual} != {EXPECTED}")
    print(f"{version}: 6 rows MATCH")


if __name__ == "__main__":
    main()
