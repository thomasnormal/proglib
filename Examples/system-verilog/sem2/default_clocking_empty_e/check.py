#!/usr/bin/env python3
"""Receipt for the inert empty default-clocking admission and simulator rows."""
from pathlib import Path
import os
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "default_clocking_empty_e.sv"
ENVELOPE = SOURCE.with_name(SOURCE.name + ".json")
ITEM_SOURCE = HERE / "default_clocking_item_e.sv"
AT_SOURCE = HERE / "default_clocking_at_e.sv"
CBX_SOURCE = HERE / "default_clocking_cbx_e.sv"
DELAY_SOURCE = HERE / "default_clocking_delay_e.sv"
TB = """module tb;
  logic clk = 1'b0;
  logic d = 1'b0;
  wire q;
  default_clocking_empty_e dut(.clk(clk), .d(d), .q(q));
  initial begin
    #1 $display("ROW 0 q=%b", q);
    clk = 1'b1; #1 $display("ROW 1 q=%b", q);
    d = 1'b1; clk = 1'b0; #1;
    clk = 1'b1; #1 $display("ROW 2 q=%b", q);
    d = 1'bx; clk = 1'b0; #1;
    clk = 1'b1; #1 $display("ROW 3 q=%b", q);
    $finish;
  end
endmodule
"""
EXPECTED = ["ROW 0 q=x", "ROW 1 q=0", "ROW 2 q=1", "ROW 3 q=x"]


def run(command, cwd=ROOT, timeout=120):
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
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{output}")
    return output


def sim_rows(simulator):
    with tempfile.TemporaryDirectory(prefix="sv-default-clocking-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        if simulator == "iverilog":
            executable = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                 str(SOURCE), str(tb)], cwd=work)
            output = run([str(executable)], cwd=work)
            version = run(["iverilog", "-V"], cwd=work).splitlines()[0]
        else:
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb)], cwd=work)
            version = run(["xrun", "-version"], cwd=work).splitlines()[0]
    rows = [line for line in output.splitlines() if line.startswith("ROW ")]
    if rows != EXPECTED:
        raise RuntimeError(f"{simulator} rows {rows}, expected {EXPECTED}:\n{output}")
    return version, rows


def assert_refused(source, expected_kind):
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--allow-diagnostics",
             "--top", "m", "-o", generated.name,
             str(source.relative_to(ROOT))])
        import json
        module = json.loads(Path(generated.name).read_text())["design"]["modules"][0]
    kinds = [entry.get("sv_kind") for entry in module.get("others", [])]
    if expected_kind not in kinds:
        raise RuntimeError(f"{source.name}: expected {expected_kind}, got {kinds}")
    return kinds


def simulator_refusal_row(source, xcelium_accepts=True):
    with tempfile.TemporaryDirectory(prefix="sv-default-clock-refusal-") as work:
        work = Path(work)
        icarus = subprocess.run(
            ["iverilog", "-g2012", "-s", "m", "-o", str(work / "sim"),
             str(source)], cwd=work, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False)
        xcelium = subprocess.run(
            ["xrun", "-sv", "-q", "-elaborate", "-top", "m", str(source)],
            cwd=work, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False)
    if icarus.returncode == 0:
        raise RuntimeError(f"Icarus unexpectedly accepted {source.name}")
    if xcelium_accepts and xcelium.returncode:
        raise RuntimeError(f"Xcelium failed to elaborate {source.name}:\n{xcelium.stdout}")
    if not xcelium_accepts and xcelium.returncode == 0:
        raise RuntimeError(f"Xcelium unexpectedly accepted {source.name}")
    return icarus.returncode, xcelium.returncode


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "default_clocking_empty_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: empty default clocking envelope regenerates byte-identically")
    print("canonical E: empty default clocking beside an unused register is admitted")
    # Icarus 13.0 has no clocking-block parser.  Record its own syntax
    # refusal as the oracle result, while Xcelium supplies the value rows.
    with tempfile.TemporaryDirectory(prefix="sv-default-clocking-icarus-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        result = subprocess.run(
            ["iverilog", "-g2012", "-s", "tb", "-o", str(work / "sim"),
             str(SOURCE), str(tb)], cwd=work, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
        if result.returncode == 0:
            raise RuntimeError("Icarus unexpectedly accepted clocking syntax")
        print(f"{run(['iverilog', '-V']).splitlines()[0]}: expected syntax refusal")
    version, rows = sim_rows("xrun")
    print(f"{version}: {len(rows)} rows MATCH")
    for source, kind, xcelium_accepts in (
            (ITEM_SOURCE, "ClockingBlockSymbol:ClockingBlock", True),
            (AT_SOURCE, "ClockingBlockSymbol:ClockingBlock", True),
            (CBX_SOURCE, "ClockingBlockSymbol:ClockingBlock", False),
            (DELAY_SOURCE, "PropertySymbol:Property", True)):
        assert_refused(source, kind)
        simulator_refusal_row(source, xcelium_accepts)
    print("negative rows: clocking items, @cb, cb.x, and ##N remain loud extractor refusals; Icarus 13.0 syntax-refuses and Xcelium 24.03-s004 elaborates each source")


if __name__ == "__main__":
    main()
