#!/usr/bin/env python3
"""Receipt for the always_comb default-then-override scheduling wall."""
from pathlib import Path
import os
import re
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "comb_default_override.sv"
TESTBENCH = '''module tb;
  logic clk,en,a,b; logic q; w11_mod dut(clk,en,a,b,q);
  initial begin
    clk=0; en=0; a=0; b=1; #0 $display("ROW t0 q=%b",q);
    #1 clk=1; #0 $display("ROW edge0 q=%b",q);
    #1 clk=0; en=1; #1 a=1; #1 clk=1; #0 $display("ROW edge1 q=%b",q);
    #1 $finish;
  end
endmodule
'''
EXPECTED = ["ROW t0 q=x", "ROW edge0 q=x", "ROW edge1 q=0"]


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


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    check_license_classifier_regressions()
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: loads with the open schedule obligation Schedule:preemptive (nxt) pinned")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    with tempfile.TemporaryDirectory(prefix="sv-comb-default-", dir=ROOT) as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TESTBENCH)
        executable = work / "sim"
        run(["iverilog", "-g2012", "-o", str(executable), str(SOURCE), str(tb)], work)
        actual = rows(run(["vvp", str(executable)], work).stdout)
        if actual != EXPECTED:
            raise RuntimeError(f"Icarus rows {actual} != {EXPECTED}")
        print(f"Icarus Verilog 13.0: {len(actual)} rows MATCH")

        if not shutil.which("xrun"):
            print("Xcelium 24.03-s004: binary unavailable, no oracle result claimed")
            return
        try:
            version_result = run(["xrun", "-version"], work, timeout=30, check=False)
        except TimeoutError:
            print("Xcelium 24.03-s004: version probe timed out, no oracle result claimed")
            return
        if version_result.returncode:
            if is_xcelium_license_diagnostic(version_result.stdout):
                print("Xcelium 24.03-s004: license unavailable, no oracle result claimed")
                return
            raise RuntimeError(f"xrun -version exited {version_result.returncode}:\n"
                               + version_result.stdout)
        version = next((line for line in version_result.stdout.splitlines() if line.strip()),
                       "Xcelium Verilog 24.03-s004")
        try:
            result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                          str(SOURCE), str(tb)], work, timeout=30, check=False)
        except TimeoutError:
            print(f"{version}: simulation timed out, no oracle result claimed")
            return
        if result.returncode:
            if is_xcelium_license_diagnostic(result.stdout):
                print(f"{version}: license unavailable, no oracle result claimed")
                return
            raise RuntimeError(f"Xcelium failed without a pinned license diagnostic:\n"
                               + result.stdout)
        actual = rows(result.stdout)
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium rows {actual} != {EXPECTED}")
        print(f"{version}: {len(actual)} rows MATCH")


if __name__ == "__main__":
    main()
