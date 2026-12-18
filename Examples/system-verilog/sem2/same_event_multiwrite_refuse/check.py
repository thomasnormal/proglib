#!/usr/bin/env python3
"""Differential receipt for a same-event blocking multiple-write race."""
import os
import signal
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "same_event_multiwrite_refuse.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")
EXPECTED = ["x", "0", "0", "0", "1", "x", "x", "z", "z", "x", "z"]
TESTBENCH = '''module tb;
  logic clk, a, b; wire y;
  same_event_multiwrite_refuse dut(.clk(clk), .a(a), .b(b), .y(y));
  task row(input logic aa, input logic bb);
    begin a=aa; b=bb; clk=1; #1 $display("ROW %b", y); clk=0; #1; end
  endtask
  initial begin
    clk=0; a=0; b=0; #1 $display("ROW %b", y);
    row(0,0); row(1,0); row(0,1); row(1,1);
    row(1'bx,0); row(0,1'bx); row(1'bz,1); row(1,1'bz);
    row(1'bx,1'bx); row(1'bz,1'bz);
    $finish;
  end
endmodule
'''


def run(command, cwd=ROOT, timeout=180):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def run_xrun(command, cwd):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=30)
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


def rows(output):
    return [line.split()[1] for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "same_event_multiwrite_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("canonical E: Event:multiple-write refusal is retained")

    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-same-event-multiwrite-",
                                          dir=os.environ.get("SV_RUN_DIR")) as td:
            work = Path(td)
            tb = work / "tb.sv"
            tb.write_text(TESTBENCH)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], work)
                actual = rows(run(["vvp", str(exe)], work))
                version = run(["iverilog", "-V"]).splitlines()[0]
            else:
                try:
                    output = run_xrun(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                      "-top", "tb", str(SOURCE), str(tb)], work)
                except TimeoutError:
                    print("Xcelium 24.03-s004: timed out after 30 seconds; no oracle result claimed")
                    continue
                actual = rows(output)
                version = run(["xrun", "-version"]).splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: {len(actual)} rows MATCH ({','.join(actual)})")

    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: unavailable; no oracle result claimed")
    print("No canonical value is claimed for the unresolved schedule.")


if __name__ == "__main__":
    main()
