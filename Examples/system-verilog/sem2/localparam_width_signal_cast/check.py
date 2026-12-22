#!/usr/bin/env python3
"""Differential receipt for a localparam-width runtime size cast."""

import json
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SRC = HERE / "localparam_width_signal_cast.sv"
ENV = SRC.with_suffix(SRC.suffix + ".json")
ICARUS_PIN = "s20250103-64-gdad78d525"
XCELIUM_PIN = "24.03-s004"


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180, check=False)
    if result.returncode:
        raise RuntimeError(f"{command[0]} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def source_rows(simulator):
    tb = """module tb;
  logic i_en;
  logic [2:0] i_cnt;
  logic [2:0] o_next;
  localparam_width_signal_cast dut(.i_en(i_en), .i_cnt(i_cnt), .o_next(o_next));
  initial begin
    i_en=0; i_cnt=3'b000; #1; $display("ROW en=0 cnt=%b out=%b", i_cnt, o_next);
    i_en=1; #1; $display("ROW en=1 cnt=%b out=%b", i_cnt, o_next);
    i_en=0; i_cnt=3'b101; #1; $display("ROW en=0 cnt=%b out=%b", i_cnt, o_next);
    i_en=1; #1; $display("ROW en=1 cnt=%b out=%b", i_cnt, o_next);
    i_en=1'bx; #1; $display("ROW en=x cnt=%b out=%b", i_cnt, o_next);
    i_en=1'bz; #1; $display("ROW en=z cnt=%b out=%b", i_cnt, o_next);
    $finish;
  end
endmodule
"""
    expected = [
        ["en=0", "cnt=000", "out=000"],
        ["en=1", "cnt=000", "out=111"],
        ["en=0", "cnt=101", "out=101"],
        ["en=1", "cnt=101", "out=100"],
        ["en=x", "cnt=101", "out=xxx"],
        ["en=z", "cnt=101", "out=xxx"],
    ]
    with tempfile.TemporaryDirectory(prefix="sv-localparam-cast-") as directory:
        work = Path(directory)
        tb_path = work / "tb.sv"
        tb_path.write_text(tb)
        if simulator == "iverilog":
            executable = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                 str(SRC), str(tb_path)], work)
            output = run(["vvp", str(executable)], work)
        else:
            output = run(["xrun", "-sv", "-q", "-top", "tb", str(SRC),
                          str(tb_path)], work)
        got = rows(output)
        if got != expected:
            raise RuntimeError(f"{simulator}: {got} != {expected}")
        return len(got)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as temporary:
        run(["python3", "extractors/sv/extract.py", "--top",
             "localparam_width_signal_cast", "-o", temporary.name,
             str(SRC.relative_to(ROOT))])
        if Path(temporary.name).read_bytes() != ENV.read_bytes():
            raise RuntimeError("stale envelope")
    envelope = json.loads(ENV.read_text())
    unsupported = []
    casts = []
    def walk(value):
        if isinstance(value, dict):
            if value.get("kind") == "Unsupported":
                unsupported.append(value)
            if value.get("kind") == "FunctionCall" and value.get("name") == "<size cast>":
                casts.append(value)
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)
    walk(envelope)
    if unsupported:
        raise RuntimeError(f"unexpected refusal: {unsupported}")
    if len(casts) != 1:
        raise RuntimeError(f"missing source-shaped size cast: {casts}")
    run(["lake", "build", "Examples.«system-verilog».sem2.localparam_width_signal_cast.agree"])
    print("ordinary route: localparam-width runtime cast is admitted")
    for simulator in ("iverilog", "xrun"):
        if simulator == "iverilog" and not shutil.which("iverilog"):
            raise RuntimeError("pinned Icarus is required")
        if simulator == "xrun" and not shutil.which("xrun"):
            raise RuntimeError("pinned Xcelium is required")
        version = run(["iverilog", "-V"] if simulator == "iverilog"
                      else ["xrun", "-version"]).splitlines()[0]
        if simulator == "iverilog" and ICARUS_PIN not in version:
            raise RuntimeError(f"unexpected Icarus version: {version}")
        if simulator == "xrun" and XCELIUM_PIN not in version:
            raise RuntimeError(f"unexpected Xcelium version: {version}")
        count = source_rows(simulator)
        print(f"{version}: {count}/6 rows MATCH")


if __name__ == "__main__":
    main()
