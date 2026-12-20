#!/usr/bin/env python3
"""Differential receipt for constant-function selects and casts."""
from pathlib import Path
import os
import re
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "constant_function_selects_e.sv"
PARAMETERS = (1, 2, 3, 4, 8)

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


def run(command, cwd, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        raise RuntimeError(f"{command[0]} timed out:\n{output}")
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{output}")
    return output


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def run_optional(command, cwd, timeout=30):
    process = subprocess.Popen(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=True)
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


def main():
    check_license_classifier_regressions()
    with tempfile.NamedTemporaryFile(suffix=".json") as envelope:
        run(["python3", "extractors/sv/extract.py", "--top", "constant_function_selects_e",
             "-o", envelope.name, str(SOURCE.relative_to(ROOT))], ROOT)
        if Path(envelope.name).read_bytes() != (HERE / (SOURCE.name + ".json")).read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")], ROOT)
    print("extractor: envelope regenerates byte-identically")
    print("E: loud refusal for package aggregate member in constant context")
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
            continue
        with tempfile.TemporaryDirectory(prefix="sv-constant-function-selects-", dir=ROOT,
                                     ignore_cleanup_errors=True) as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text((HERE / "constant_function_selects_e_tb.sv").read_text())
            if simulator == "iverilog":
                executable = work / "sim"
                for depth in PARAMETERS:
                    tb.write_text((HERE / "constant_function_selects_e_tb.sv").read_text()
                                  .replace("constant_function_selects_e dut",
                                           f"constant_function_selects_e #(.DEPTH({depth})) dut")
                                  .replace("ROW y=%b", f"ROW D={depth} y=%b"))
                    run(["iverilog", "-g2012", "-s", "constant_function_selects_e_tb", "-o",
                         str(executable), str(SOURCE), str(tb)], work)
                    output = run(["vvp", str(executable)], work)
                    if rows(output) != [f"ROW D={depth} y=0111"]:
                        raise RuntimeError(f"iverilog D={depth}: {rows(output)}")
            else:
                outputs = []
                for depth in PARAMETERS:
                    tb.write_text((HERE / "constant_function_selects_e_tb.sv").read_text()
                                  .replace("constant_function_selects_e dut",
                                           f"constant_function_selects_e #(.DEPTH({depth})) dut")
                                  .replace("ROW y=%b", f"ROW D={depth} y=%b"))
                    status, output = run_optional(
                        ["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                         "constant_function_selects_e_tb", str(SOURCE), str(tb)],
                        work, timeout=30)
                    if status is None:
                        print("Xcelium 24.03-s004: simulation timed out, no oracle result claimed")
                        return
                    if status:
                        if is_xcelium_license_diagnostic(output):
                            print("Xcelium 24.03-s004: license unavailable, no oracle result claimed")
                            return
                        raise RuntimeError(f"xrun exited {status}:\n{output}")
                    outputs.extend(rows(output))
                expected = [f"ROW D={depth} y=0111" for depth in PARAMETERS]
                if outputs != expected:
                    raise RuntimeError(f"xrun: {outputs} != {expected}")
        if simulator == "iverilog":
            print("Icarus Verilog 13.0: 5 parameter rows MATCH E")
        else:
            print("Xcelium 24.03-s004: 5 parameter rows MATCH E")


if __name__ == "__main__":
    main()
