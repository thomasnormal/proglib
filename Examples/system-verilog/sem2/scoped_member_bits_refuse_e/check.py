#!/usr/bin/env python3
"""Receipt for the scoped-member `$bits` admission wall."""
from pathlib import Path
import os
import re
import signal
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "scoped_member_bits_refuse_e.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")
EXPECTED = [
    ["a=000", "b=000"],
    ["a=ab0", "b=ab0"],
    ["a=xxx", "b=xxx"],
    ["a=zzz", "b=zzz"],
]
TESTBENCH = """module tb;
  logic [11:0] a;
  wire [11:0] b;
  m dut(.a(a), .b(b));
  initial begin
    a = 12'h000; #1 $display("ROW a=%h b=%h", a, b);
    a = 12'hab0; #1 $display("ROW a=%h b=%h", a, b);
    a = 12'hxxx; #1 $display("ROW a=%h b=%h", a, b);
    a = 12'hzzz; #1 $display("ROW a=%h b=%h", a, b);
    $finish;
  end
endmodule
"""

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
    if process.returncode:
        raise RuntimeError(f"{command} exited {process.returncode}\n{output}")
    return output


def run_optional(command, cwd=ROOT, timeout=30):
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
        return None, output
    return process.returncode, output


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    check_license_classifier_regressions()
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "m",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    print("extractor: envelope regenerates byte-identically")

    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(ENVELOPE)])
    refusal = "aggregate default shape is unsupported"
    if refusal not in census:
        raise RuntimeError(f"missing canonical refusal: {census}")
    print("canonical E: REFUSED — package aggregate default shape is unsupported")

    with tempfile.TemporaryDirectory(prefix="sv-scoped-member-iverilog-") as work:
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
        print(f"{version}: 4 source rows MATCH (12-bit port interpretation)")

    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-scoped-member-xcelium-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TESTBENCH)
        status, output = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                       "-top", "tb", str(SOURCE), str(tb)], work)
    if status is None:
        print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
    elif status and is_xcelium_license_diagnostic(output):
        print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
    elif status:
        raise RuntimeError(output)
    else:
        actual = rows(output)
        if actual == EXPECTED:
            print("Xcelium 24.03-s004: 4 source rows MATCH (12-bit port interpretation)")
        else:
            print(f"Xcelium 24.03-s004: rows {actual}; simulator disagreement retained")


if __name__ == "__main__":
    main()
