#!/usr/bin/env python3
"""Differential receipt for the default-then-override scheduling wall."""
from pathlib import Path
import os
import re
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "schedule_preemptive_refuse_e.sv"
ENVELOPE = SOURCE.with_suffix(SOURCE.suffix + ".json")
EXPECTED = [
    ["sel=0", "a=0", "b=f", "y=5"],
    ["sel=1", "a=0", "b=f", "y=a"],
    ["sel=x", "a=0", "b=f", "y=5"],
    ["sel=z", "a=0", "b=f", "y=5"],
    ["sel=0", "a=x", "b=3", "y=x"],
    ["sel=1", "a=x", "b=3", "y=6"],
    ["sel=x", "a=x", "b=3", "y=x"],
    ["sel=z", "a=z", "b=x", "y=x"],
]
TESTBENCH = r'''module tb;
  logic i_sel; logic [3:0] i_a, i_b; wire [3:0] o_y;
  schedule_preemptive_refuse_e dut(.i_sel(i_sel), .i_a(i_a), .i_b(i_b), .o_y(o_y));
  task row(input logic s, input logic [3:0] a, input logic [3:0] b);
    begin i_sel=s; i_a=a; i_b=b; #1 $display("ROW sel=%b a=%h b=%h y=%h", i_sel,i_a,i_b,o_y); end
  endtask
  initial begin
    row(1'b0,4'h0,4'hf); row(1'b1,4'h0,4'hf); row(1'bx,4'h0,4'hf); row(1'bz,4'h0,4'hf);
    row(1'b0,4'hx,4'h3); row(1'b1,4'hx,4'h3); row(1'bx,4'hx,4'h3); row(1'bz,4'hz,4'hx);
    $finish;
  end
endmodule'''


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
        raise RuntimeError(f"{command[0]} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    check_license_classifier_regressions()
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        result = run(["python3", "extractors/sv/extract.py", "--top",
                      "schedule_preemptive_refuse_e", "-o", generated.name,
                      str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    print("extractor: envelope regenerates byte-identically")

    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E2: LOADS; retained E0: REFUSED — Schedule:preemptive")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    with tempfile.TemporaryDirectory(prefix="sv-schedule-preemptive-", dir=ROOT) as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TESTBENCH)
        executable = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
             str(SOURCE), str(tb)], work)
        actual = rows(run(["vvp", str(executable)], work).stdout)
        if actual != EXPECTED:
            raise RuntimeError(f"Icarus rows {actual} != {EXPECTED}")
        version = run(["iverilog", "-V"], check=False).stdout.splitlines()[0]
        print(f"{version}: eight source rows MATCH")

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
            raise RuntimeError("xrun -version failed without a pinned license diagnostic:\n"
                               + version_result.stdout)
        version_lines = version_result.stdout.splitlines()
        version = next((line for line in version_lines if line.strip()),
                       "Xcelium Verilog 24.03-s004")
        try:
            sim = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                       str(SOURCE), str(tb)], work, timeout=30, check=False)
        except TimeoutError:
            print(f"{version}: simulation timed out, no oracle result claimed")
            return
        if sim.returncode:
            if is_xcelium_license_diagnostic(sim.stdout):
                print(f"{version}: license unavailable, no oracle result claimed")
                return
            raise RuntimeError(f"Xcelium failed without a pinned license diagnostic:\n{sim.stdout}")
        actual = rows(sim.stdout)
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium rows {actual} != {EXPECTED}")
        print(f"{version}: eight source rows MATCH")


if __name__ == "__main__":
    main()
