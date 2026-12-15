#!/usr/bin/env python3
"""Differentially check signed 4-state to 2-state explicit casts."""

from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "harness/sv"))
from xcelium_probe import probe_xcelium  # noqa: E402

TARGETS = [("byte", 8), ("shortint", 16), ("int", 32), ("longint", 64)]
WIDTHS = [1, 4, 8, 16, 32]
SOURCES = [(signed, width) for signed in (False, True) for width in WIDTHS]


def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out


def cases():
    result = []
    index = 0
    for signed, width in SOURCES:
        for target, target_width in TARGETS:
            result.append((index, signed, width, target, target_width))
            index += 1
    return result


def source_text():
    ports = []
    body = []
    for index, signed, width, target, target_width in cases():
        sign = " signed" if signed else ""
        ports.append(f"  input logic{sign} [{width - 1}:0] a{index}")
        ports.append(f"  output logic [{target_width - 1}:0] y{index}")
        body.append(f"    y{index} = {target}'(a{index});")
    return ("module two_state_cast_battery (\n" + ",\n".join(ports) +
            "\n);\n  always_comb begin\n" + "\n".join(body) +
            "\n  end\nendmodule\n")


def testbench_text():
    declarations = []
    outputs = []
    for index, signed, width, _, target_width in cases():
        sign = " signed" if signed else ""
        declarations.append(f"  logic{sign} [{width - 1}:0] a{index};")
        declarations.append(f"  wire [{target_width - 1}:0] y{index};")
        outputs.append(f"y{index}")
    assigns = ", ".join(f".a{i}(a{i}), .y{i}(y{i})" for i, *_ in cases())
    display = ("$display(\"ROW %0d " + " ".join("%b" for _ in outputs) +
               "\", row, " + ", ".join(outputs) + ");")
    set_zero = "\n".join(f"    a{i} = {w}'b" + "0" * w + ";"
                          for i, _, w, _, _ in cases())
    set_ones = "\n".join(f"    a{i} = {w}'b" + "1" * w + ";"
                          for i, _, w, _, _ in cases())
    set_x = "\n".join(f"    a{i} = {w}'b" + "x" * w + ";"
                       for i, _, w, _, _ in cases())
    set_z = "\n".join(f"    a{i} = {w}'b" + "z" * w + ";"
                       for i, _, w, _, _ in cases())
    return ("module two_state_cast_battery_tb;\n" + "\n".join(declarations) +
            f"\n  two_state_cast_battery dut({assigns});\n  integer row;\n  initial begin\n"
            f"{set_zero}\n    #1; row = 0; {display}\n"
            f"{set_ones}\n    #1; row = 1; {display}\n"
            f"{set_x}\n    #1; row = 2; {display}\n"
            f"{set_z}\n    #1; row = 3; {display}\n"
            "    $finish;\n  end\nendmodule\n")


def simulator_rows(tool, source, testbench, work):
    source_path = work / "battery.sv"
    tb_path = work / "battery_tb.sv"
    source_path.write_text(source)
    tb_path.write_text(testbench)
    if tool == "iverilog":
        exe = work / "sim"
        out = run(["iverilog", "-g2012", "-s", "two_state_cast_battery_tb",
                   "-o", str(exe), str(source_path), str(tb_path)], work)
        del out
        output = run(["vvp", str(exe)], work)
    else:
        output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                      "-top", "two_state_cast_battery_tb", str(source_path),
                      str(tb_path)], work)
    rows = []
    for line in output.splitlines():
        if line.startswith("ROW "):
            fields = line.split()
            rows.append(fields[2:])
    if len(rows) != 4 or any(len(row) != len(cases()) for row in rows):
        raise RuntimeError(f"{tool}: malformed battery output:\n{output}")
    return rows


def lean_string(value):
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_list(values):
    return "[" + ", ".join(lean_string(value) for value in values) + "]"


def e_rows(envelope, sim_rows, work):
    stimuli = []
    inputs = [(index, width) for index, _, width, _, _ in cases()]
    for pattern in ("0", "1", "x", "z"):
        fields = []
        for index, width in inputs:
            if pattern == "0":
                value = f"LVec.ofNat {width} 0"
            elif pattern == "1":
                value = f"LVec.ofNat {width} {(1 << width) - 1}"
            else:
                value = f"LVec.lit {lean_string(pattern * width)}"
            fields.append(f"({lean_string(f'a{index}')}, {value})")
        stimuli.append("[" + ", ".join(fields) + "]")
    output_names = [f"y{index}" for index, *_ in cases()]
    expected = "[" + ", ".join(lean_list(row) for row in sim_rows) + "]"
    lean = f'''import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.RunEArray
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 probe from {lean_string(str(envelope))}
def stimulus : List SvState := [{', '.join(stimuli)}]
def outputs : Res (List (List String)) := do
  let rows ← runE0Array (Elab.ofDesign2 probe.sem) σ_src 512 stimulus
  .ok (rows.map fun r =>
    let v := Elab.view (Elab.ofDesign2 probe.sem) r.2.store
    [{', '.join(f'SvState.showSignal v {lean_string(name)}' for name in output_names)}])
#eval outputs
#guard outputs == .ok {expected}
'''
    path = work / "battery.lean"
    path.write_text(lean)
    run(["lake", "env", "lean", str(path)], ROOT)
    return sim_rows


def main():
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus Verilog is required")
    source = source_text()
    testbench = testbench_text()
    with tempfile.TemporaryDirectory(prefix="sv-two-state-cast-") as temp:
        work = Path(temp)
        iverilog_rows = simulator_rows("iverilog", source, testbench, work)
        print(f"Icarus: {len(cases()) * 4} rows")
        if shutil.which("xrun"):
            status, details = probe_xcelium()
            print(details)
            if status == 0:
                xcelium_rows = simulator_rows("xrun", source, testbench, work)
                if xcelium_rows != iverilog_rows:
                    raise RuntimeError("Icarus and Xcelium disagree on the 40-case battery")
                print(f"Xcelium: {len(cases()) * 4} rows MATCH Icarus")
            elif status == 77:
                print("Xcelium: no oracle result (license unavailable)")
            else:
                raise RuntimeError("Xcelium readiness probe failed")
        else:
            print("Xcelium: no oracle result (xrun unavailable)")

        regen = work / "representative.json"
        run(["python3", "extractors/sv/extract.py", "--top",
             "two_state_signed_cast_probe", "-o", str(regen),
             str(HERE / "two_state_signed_cast_probe.sv")])
        if regen.read_bytes() != (HERE / "two_state_signed_cast_probe.sv.json").read_bytes():
            raise RuntimeError("representative envelope is stale")
        run(["lake", "env", "lean", str(HERE / "agree.lean")])
        print("representative extractor and canonical-E guard: PASS")

        envelope = work / "battery.json"
        source_path = work / "battery.sv"
        source_path.write_text(source)
        run(["python3", "extractors/sv/extract.py", "--top",
             "two_state_cast_battery", "-o", str(envelope), str(source_path)])
        e_rows(envelope, iverilog_rows, work)
        print("canonical E: 160/160 rows MATCH simulator oracle")


if __name__ == "__main__":
    main()
