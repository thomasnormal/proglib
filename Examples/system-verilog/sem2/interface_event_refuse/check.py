#!/usr/bin/env python3
"""Receipt for a named refusal at an interface-member event control."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "interface_event_refuse.sv"
ENVELOPE = HERE / "interface_event_refuse.sv.json"


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "interface_event_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(ENVELOPE)])
    if "ExtractorInternal:" in census or "InstanceSymbol:interface" not in census:
        raise RuntimeError(census)
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: named InstanceSymbol:interface refusal")

    tb = """module tb; logic clk; interface_event_refuse dut(); initial begin clk=1'b0; #1 $finish; end endmodule\n"""
    with tempfile.TemporaryDirectory(prefix="sv-interface-event-") as work:
        work = Path(work)
        tb_path = work / "tb.sv"
        tb_path.write_text(tb)
        exe = work / "sim"
        iverilog = shutil.which("iverilog")
        if not iverilog:
            raise RuntimeError("Icarus Verilog 13.0 is required on PATH")
        run([iverilog, "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(tb_path)], work)
        print("Icarus Verilog 13.0: source compiles")

    xrun = "/opt/cadence/installs/XCELIUM2403/tools/bin/64bit/xrun"
    if not os.path.exists(xrun):
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-interface-event-xcelium-") as work:
        work = Path(work)
        tb_path = work / "tb.sv"
        tb_path.write_text(tb)
        run([xrun, "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
             str(SOURCE), str(tb_path)], work)
    print("Xcelium 24.03-s004: source compiles")


if __name__ == "__main__":
    main()
