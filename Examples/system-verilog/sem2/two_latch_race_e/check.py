#!/usr/bin/env python3
"""Receipt for the reactive latch active-region scheduling wall."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "two_latch_race_e.sv"
ENVELOPE = HERE / "two_latch_race_e.sv.json"
TB = r'''module tb;
  logic a, b, y;
  two_latch_race_e dut(.a(a), .b(b), .y(y));
  integer cycle = 0;
  initial begin
    #1;
    $display("T0 y=%b", y);
    $display("START y=%b", y);
    a = 1'b0; b = 1'b1; #1; $display("CYCLE %0d y=%b", cycle, y); cycle = cycle + 1;
    a = 1'b1; b = 1'b0; #1; $display("CYCLE %0d y=%b", cycle, y); cycle = cycle + 1;
    a = 1'b0; b = 1'b0; #1; $display("CYCLE %0d y=%b", cycle, y); cycle = cycle + 1;
    a = 1'b1; b = 1'b1; #1; $display("CYCLE %0d y=%b", cycle, y); cycle = cycle + 1;
    a = 1'b0; b = 1'b1; #1; $display("CYCLE %0d y=%b", cycle, y); cycle = cycle + 1;
    a = 1'b1; b = 1'b0; #1; $display("CYCLE %0d y=%b", cycle, y); cycle = cycle + 1;
    $finish;
  end
endmodule'''
EXPECTED = {
    "iverilog": ["T0 y=x", "START y=x", "CYCLE 0 y=1", "CYCLE 1 y=1",
                 "CYCLE 2 y=0", "CYCLE 3 y=0", "CYCLE 4 y=1", "CYCLE 5 y=1"],
    "xrun": ["T0 y=x", "START y=x", "CYCLE 0 y=1", "CYCLE 1 y=0",
             "CYCLE 2 y=0", "CYCLE 3 y=1", "CYCLE 4 y=1", "CYCLE 5 y=0"],
}

def run(cmd, cwd=ROOT):
    return subprocess.run(cmd, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=180).stdout

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as fresh:
        run(["python3", "extractors/sv/extract.py", "--top", "two_latch_race_e",
             "-o", fresh.name, str(SOURCE.relative_to(ROOT))])
        if Path(fresh.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    traces = {}
    for sim in ("iverilog", "xrun"):
        if sim == "xrun" and shutil.which("xrun") is None:
            continue
        with tempfile.TemporaryDirectory(prefix="sv-two-latch-race-") as work:
            tb = Path(work) / "tb.sv"
            tb.write_text(TB)
            if sim == "iverilog":
                exe = Path(work) / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], Path(work))
                output = run(["vvp", str(exe)], Path(work))
                version = run(["iverilog", "-V"], Path(work)).splitlines()[0]
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                              "-top", "tb", str(SOURCE), str(tb)], Path(work))
                version = run(["xrun", "-version"], Path(work)).splitlines()[0]
        trace = [line.strip() for line in output.splitlines()
                 if line.startswith(("T0 ", "START ", "CYCLE "))]
        if trace != EXPECTED[sim]:
            raise RuntimeError(f"{sim}: {trace} != {EXPECTED[sim]}")
        traces[sim] = trace
        print(f"{version}: {len(trace)} rows MATCH")
    if set(traces) == {"iverilog", "xrun"} and traces["iverilog"] == traces["xrun"]:
        raise RuntimeError("expected the active-region traces to disagree")
    print("ordinary route: exact AlwaysLatch refusal; no canonical value claimed")
    if set(traces) == {"iverilog", "xrun"}:
        print("DECLARED SCHEDULER DIFFERENCE: Icarus and Xcelium traces differ")

if __name__ == "__main__":
    main()
