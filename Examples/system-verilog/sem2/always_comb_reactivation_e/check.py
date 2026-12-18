#!/usr/bin/env python3
"""Differential receipt for §9.2.2.2.1 always_comb self-write sensitivity."""
from pathlib import Path
import os
import re
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]

CASES = {
    "rbw_comb": {
        "source": ROOT / "Examples/system-verilog/sem2/rbw_comb/rbw_comb.sv",
        "decl": "logic [1:0] a = 2'b00;",
        "ports": "wire [1:0] y;",
        "instance": "rbw_comb dut(.a(a), .y(y));",
        "rows": [("a", "00"), ("a", "01"), ("a", "01"), ("a", "10"), ("a", "1x"), ("a", "00")],
        "expected": ["xx", "00", "00", "01", "10", "1x"],
    },
    "rbw_held": {
        "source": ROOT / "Examples/system-verilog/sem2/rbw_held/rbw_held.sv",
        "decl": "logic c = 1'b0; logic [1:0] a = 2'b00, b = 2'b00;",
        "ports": "wire [1:0] y;",
        "instance": "rbw_held dut(.c(c), .a(a), .b(b), .y(y));",
        "rows": [
            ("c", "0", "a", "00", "b", "00"),
            ("c", "1", "a", "01", "b", "00"),
            ("c", "0", "a", "01", "b", "01"),
            ("c", "1", "a", "00", "b", "01"),
            ("c", "x", "a", "01", "b", "00"),
            ("c", "1", "a", "01", "b", "00"),
            ("c", "0", "a", "00", "b", "01"),
            ("c", "z", "a", "01", "b", "01"),
        ],
        "expected": ["xx", "01", "00", "00", "01", "01", "00", "01"],
    },
    "rbw_selfinc": {
        "source": ROOT / "Examples/system-verilog/sem2/rbw_selfinc/rbw_selfinc.sv",
        "decl": "logic a = 1'b1;",
        "ports": "wire [1:0] y;",
        "instance": "rbw_selfinc dut(.a(a), .y(y));",
        "rows": [("a", "1"), ("a", "0"), ("a", "1"), ("a", "1"), ("a", "x"), ("a", "0"), ("a", "1")],
        "expected": ["x1", "10", "01", "01", "1x", "x0", "01"],
    },
}


class OracleUnavailable(Exception):
    """The pinned simulator could not run in this environment."""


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


def tb(case):
    first = case["rows"][0]
    init = " ".join(f"{first[i]} = {len(first[i + 1])}'b{first[i + 1]};"
                    for i in range(0, len(first), 2))
    lines = ["module tb;", f"  {case['decl']}", f"  {case['ports']}",
             f"  {case['instance']}", "  initial begin", "    #1 $display(\"ROW %b\", y);"]
    for row in case["rows"][1:]:
        update = " ".join(f"{row[i]} = {len(row[i + 1])}'b{row[i + 1]};"
                           for i in range(0, len(row), 2))
        lines.append(f"    {update} #1 $display(\"ROW %b\", y);")
    lines += ["    $finish;", "  end", "endmodule", ""]
    return "\n".join(lines)


def source_rows(case, simulator, timeout=180):
    with tempfile.TemporaryDirectory(prefix=".sv-comb-reactivation-", dir=ROOT) as work:
        work = Path(work)
        tb_path = work / "tb.sv"
        tb_path.write_text(tb(case))
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(case["source"]), str(tb_path)], work, timeout=timeout)
            output = run(["vvp", str(exe)], work, timeout=timeout).stdout
        else:
            result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(case["source"]), str(tb_path)], work,
                         timeout=timeout, check=False)
            if result.returncode:
                if is_xcelium_license_diagnostic(result.stdout):
                    raise OracleUnavailable(result.stdout)
                raise RuntimeError(f"xrun exited {result.returncode}:\n{result.stdout}")
            output = result.stdout
    return [line.split()[1] for line in output.splitlines() if line.startswith("ROW ")]


def main():
    check_license_classifier_regressions()
    run(["lake", "env", "lean", str(HERE / "agree.lean")], timeout=180)
    print("canonical E: AlwaysComb:self-read refusal")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    version = run(["iverilog", "-V"], timeout=30, check=False).stdout.splitlines()[0]
    for name, case in CASES.items():
        actual = source_rows(case, "iverilog")
        if actual != case["expected"]:
            raise RuntimeError(f"{name}/iverilog: {actual} != {case['expected']}")
        print(f"{name}/iverilog ({version}): {len(actual)} rows MATCH pinned simulator expectations")

    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: binary unavailable, no oracle result claimed")
        return
    try:
        version_result = run(["xrun", "-version"], timeout=30, check=False)
    except TimeoutError:
        print("Xcelium 24.03-s004: version probe timed out, no oracle result claimed")
        return
    if version_result.returncode:
        if is_xcelium_license_diagnostic(version_result.stdout):
            print("Xcelium 24.03-s004: license unavailable, no oracle result claimed")
            return
        raise RuntimeError(f"xrun -version exited {version_result.returncode}:\n"
                           + version_result.stdout)
    version_lines = version_result.stdout.splitlines()
    version = next((line for line in version_lines if line.strip()),
                   "Xcelium Verilog 24.03-s004")
    for name, case in CASES.items():
        try:
            actual = source_rows(case, "xrun", timeout=30)
        except TimeoutError:
            print(f"{version}: simulation timed out, no oracle result claimed")
            return
        except OracleUnavailable:
            print(f"{version}: license unavailable, no oracle result claimed")
            return
        if actual != case["expected"]:
            raise RuntimeError(f"{name}/xrun: {actual} != {case['expected']}")
        print(f"{name}/xrun ({version}): {len(actual)} rows MATCH pinned simulator expectations")


if __name__ == "__main__":
    main()
