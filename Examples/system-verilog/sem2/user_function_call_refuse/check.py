#!/usr/bin/env python3
"""Differential receipt for a continuous user-function call refusal."""
from pathlib import Path
import os
import re
import signal
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "user_function_call_refuse.sv"
ENVELOPE = HERE / "user_function_call_refuse.sv.json"
EXPECTED = [["a=00000000", "y=00000000"],
            ["a=00000001", "y=00000010"],
            ["a=10000000", "y=00000000"],
            ["a=11111111", "y=11111110"],
            ["a=xxxxxxxx", "y=xxxxxxxx"],
            ["a=zzzzzzzz", "y=xxxxxxxx"]]


_XCELIUM_LICENSE_DIAGNOSTIC = re.compile(
    r"(?im)^\s*(?:xrun\s*:\s*)?\*(?:E|F),NOLICN(?![A-Za-z0-9_])"
)
_LICENSE_CLASSIFIER_REGRESSIONS = (
    "xrun: *E,FILE: cannot open source license.sv",
    "xrun: *E,FILE: cannot read checkout.tmp",
    "xrun: *E,FILE: licensing_error.sv has invalid syntax",
    "xrun: *E,NAME: unknown identifier NOLICN_FILE",
)


def is_xcelium_license_diagnostic(output):
    """Recognize Cadence's pinned NOLICN diagnostic, not filename substrings."""
    return _XCELIUM_LICENSE_DIAGNOSTIC.search(output) is not None


def check_license_classifier_regressions():
    for output in _LICENSE_CLASSIFIER_REGRESSIONS:
        if is_xcelium_license_diagnostic(output):
            raise RuntimeError(f"license classifier collision: {output}")


def run(command, cwd=ROOT, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        raise TimeoutError(output or exc.stdout or "") from exc
    if process.returncode:
        raise RuntimeError(f"{command} exited {process.returncode}\n{output}")
    return output


def run_optional(command, cwd, timeout=30):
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
        return None, output
    return process.returncode, output


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


TESTBENCH = """module tb;
  logic [7:0] a;
  wire [7:0] y;
  user_function_call_refuse dut(.a(a), .y(y));
  initial begin
    a = 8'h00; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'h01; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'h80; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'hff; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'hxx; #1 $display("ROW a=%b y=%b", a, y);
    a = 8'hzz; #1 $display("ROW a=%b y=%b", a, y);
    $finish;
  end
endmodule
"""


def main():
    check_license_classifier_regressions()
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "user_function_call_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: exact user-function call refusal")
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-user-function-",
                                          dir=os.environ.get("SV_RUN_DIR")) as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TESTBENCH)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], work)
                actual = rows(run(["vvp", str(exe)], work))
                version = run(["iverilog", "-V"]).splitlines()[0]
            else:
                status, output = run_optional(
                    ["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                     "-top", "tb", str(SOURCE), str(tb)], work)
                if status is None:
                    print("Xcelium 24.03-s004: timed out after 30 seconds; no oracle result claimed")
                    continue
                if status:
                    if is_xcelium_license_diagnostic(output):
                        print("Xcelium 24.03-s004: license unavailable; no oracle result claimed")
                        continue
                    raise RuntimeError(f"xrun exited {status}\n{output}")
                actual = rows(output)
                version_status, version_output = run_optional(["xrun", "-version"], ROOT)
                if version_status is None:
                    print("Xcelium 24.03-s004: version probe timed out; no oracle result claimed")
                    continue
                if version_status:
                    if is_xcelium_license_diagnostic(version_output):
                        print("Xcelium 24.03-s004: license unavailable; no oracle result claimed")
                        continue
                    raise RuntimeError(f"xrun -version exited {version_status}\n{version_output}")
                version = version_output.splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: 6 rows MATCH")

    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: unavailable; no oracle result claimed")


if __name__ == "__main__":
    main()
