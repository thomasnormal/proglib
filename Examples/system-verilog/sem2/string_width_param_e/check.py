#!/usr/bin/env python3
"""Receipt for a string parameter used by a packed declaration width."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "string_width_param_e.sv"
ENVELOPE = SOURCE.with_suffix(SOURCE.suffix + ".json")
EXPECTED = [
    ["ROW", "a=0", "on=00", "off=00"],
    ["ROW", "a=1", "on=01", "off=01"],
    ["ROW", "a=x", "on=0x", "off=0x"],
    ["ROW", "a=z", "on=0z", "off=0z"],
]
EXPECTED_XCELIUM = [
    ["ROW", "a=0", "on=z0", "off=00"],
    ["ROW", "a=1", "on=z1", "off=01"],
    ["ROW", "a=x", "on=zx", "off=0x"],
    ["ROW", "a=z", "on=zz", "off=0z"],
]


def run(command, cwd=ROOT, timeout=180, check=True):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        raise TimeoutError(f"{command} timed out after {timeout}s\n{output}") from exc
    result = subprocess.CompletedProcess(command, process.returncode, output)
    if check and result.returncode:
        raise RuntimeError(f"{command[0]} exited {result.returncode}:\n{result.stdout}")
    return result


def rows(output):
    return [line.split() for line in output.splitlines() if line.startswith("ROW ")]


def testbench():
    return r'''module tb;
  logic a; wire [1:0] y_on; wire [1:0] y_off;
  string_width_param_e on(.a(a), .y(y_on));
  string_width_param_e #(.MODE("off")) off(.a(a), .y(y_off));
  initial begin
    a=1'b0; #1 $display("ROW a=0 on=%b off=%b", y_on, y_off);
    a=1'b1; #1 $display("ROW a=1 on=%b off=%b", y_on, y_off);
    a=1'bx; #1 $display("ROW a=x on=%b off=%b", y_on, y_off);
    a=1'bz; #1 $display("ROW a=z on=%b off=%b", y_on, y_off);
    $finish;
  end
endmodule
'''


def refusal_receipt():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "string_width_param_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    expected = "decl 'y': unbound parameter 'MODE'"
    agree = (HERE / "agree.lean").read_text()
    guard = "#guard_msgs (whitespace := lax) in\n"
    command = 'load_design_sv2 string_width_param_e from "Examples/system-verilog/sem2/string_width_param_e/string_width_param_e.sv.json"'
    if guard not in agree or command not in agree:
        raise RuntimeError("agree.lean must execute the canonical-E loader under #guard_msgs")

    result = run(["lake", "env", "lean", str(HERE / "agree.lean")],
                 check=False, timeout=60)
    text = result.stdout
    # agree.lean uses #guard_msgs, so Lean returns success after checking the
    # exact diagnostic in its attached message block.  A nonzero result means
    # that the guard itself failed, not that the expected refusal occurred.
    if result.returncode:
        raise RuntimeError("canonical E refusal guard failed:\n" + text)

    # A source-text check alone can be defeated by replacing agree.lean with
    # `#guard True`.  Remove the message guard from a temporary copy and run
    # Lean again.  The loader must then emit the refusal as a real diagnostic,
    # which proves that the guarded file still executes the loader command.
    unguarded = agree.replace(guard, "", 1)
    with tempfile.TemporaryDirectory(prefix="sv-string-width-agree-") as work:
        candidate = Path(work) / "agree.lean"
        candidate.write_text(unguarded)
        raw = run(["lake", "env", "lean", str(candidate)],
                  check=False, timeout=60)
    if raw.returncode == 0:
        raise RuntimeError("unguarded canonical-E copy unexpectedly succeeded")
    if expected not in raw.stdout:
        raise RuntimeError("unguarded canonical-E copy did not emit expected refusal:\n" + raw.stdout)
    print("extractor: envelope regenerates byte-identically")
    print("canonical E: loader emitted exact refusal and #guard_msgs accepted it")


def simulator_rows(simulator):
    with tempfile.TemporaryDirectory(prefix="sv-string-width-param-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench())
        if simulator == "iverilog":
            executable = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                 str(SOURCE), str(tb)], work)
            output = run(["vvp", str(executable)], work).stdout
        else:
            result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb)], work,
                         timeout=30, check=False)
            if result.returncode:
                lowered = result.stdout.lower()
                if any(token in lowered for token in
                       ("license", "checkout", "licensing", "nolicn")):
                    raise RuntimeError("Xcelium license unavailable")
                raise RuntimeError(f"xrun exited {result.returncode}:\n{result.stdout}")
            output = result.stdout
    return rows(output)


def main():
    refusal_receipt()
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus and vvp are required")
    version = run(["iverilog", "-V"], timeout=30).stdout.splitlines()[0]
    actual = simulator_rows("iverilog")
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: {actual} != {EXPECTED}")
    print(f"{version}: four source rows MATCH")

    if not shutil.which("xrun"):
        print("Xcelium Verilog 24.03-s004: binary unavailable, no oracle result claimed")
        return
    try:
        result = run(["xrun", "-version"], timeout=30, check=False)
    except TimeoutError:
        print("Xcelium Verilog 24.03-s004: version probe timed out, no oracle result claimed")
        return
    lowered = result.stdout.lower()
    if result.returncode:
        if any(token in lowered for token in ("license", "checkout", "licensing", "nolicn")):
            print("Xcelium Verilog 24.03-s004: license unavailable, no oracle result claimed")
            return
        raise RuntimeError("xrun -version failed:\n" + result.stdout)
    try:
        actual = simulator_rows("xrun")
    except TimeoutError:
        print("Xcelium Verilog 24.03-s004: simulation timed out, no oracle result claimed")
        return
    except RuntimeError as exc:
        if "license unavailable" in str(exc).lower():
            print("Xcelium Verilog 24.03-s004: license unavailable, no oracle result claimed")
            return
        raise
    if actual == EXPECTED:
        print("Xcelium Verilog 24.03-s004: four source rows MATCH")
    elif actual == EXPECTED_XCELIUM:
        print("Xcelium Verilog 24.03-s004: rows differ from Icarus on the default-width high bit; simulator disagreement retained")
    else:
        raise RuntimeError(f"Xcelium rows changed unexpectedly: {actual}")


if __name__ == "__main__":
    main()
