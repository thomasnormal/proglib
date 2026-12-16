#!/usr/bin/env python3
"""Differential rows for sized casts of unpacked memory reads."""
from pathlib import Path
import os, shutil, signal, subprocess, tempfile, sys
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "harness/sv"))
from xcelium_probe import probe_xcelium

def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out

def rows(output):
    return [line.split()[2:] for line in output.splitlines() if line.startswith("ROW ")]

def tb():
    return '''module memory_operand_cast_e_tb;
  logic [1:0] i;
  wire [7:0] u8; wire [3:0] u4; wire [15:0] u16;
  wire [7:0] s8; wire [15:0] s16;
  memory_operand_cast_e #(.W(8), .P(4)) dut(.i(i), .u8(u8), .u4(u4), .u16(u16), .s8(s8), .s16(s16));
  task row(input logic [1:0] v);
    begin i = v; #1; $display("ROW %b %b %b %b %b %b", i, u8, u4, u16, s8, s16); end
  endtask
  initial begin row(2'b00); row(2'b01); row(2'b10); row(2'b11); row(2'bxx); row(2'b1z); $finish; end
endmodule
'''

def main():
    expected = [
      ["00010010", "0010", "0000000000010010", "11111110", "1111111111111110"],
      ["11110000", "0000", "0000000011110000", "11111000", "1111111111111000"],
      ["xxxx0101", "0101", "00000000xxxx0101", "01111111", "0000000001111111"],
      ["zzzz0011", "0011", "00000000zzzz0011", "10000000", "1111111110000000"],
      ["xxxxxxxx", "xxxx", "00000000xxxxxxxx", "xxxxxxxx", "xxxxxxxxxxxxxxxx"],
      ["xxxxxxxx", "xxxx", "00000000xxxxxxxx", "xxxxxxxx", "xxxxxxxxxxxxxxxx"],
    ]
    run(["lake", "env", "lean", "Examples/system-verilog/sem2/memory_operand_cast_e/agree.lean"])
    print("E: 6 known/unknown memory-cast rows MATCH")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    simulators = ["iverilog"]
    if shutil.which("xrun"):
        status, details = probe_xcelium(); print(details)
        if status == 0: simulators.append("xrun")
        elif status == 77: print("no Xcelium result: explicit license refusal")
        else: raise RuntimeError("Xcelium readiness probe failed")
    for simulator in simulators:
        with tempfile.TemporaryDirectory(prefix="sv-e-memory-cast-") as work:
            tbpath = Path(work) / "tb.sv"; tbpath.write_text(tb())
            src = str(HERE / "memory_operand_cast_e.sv")
            if simulator == "iverilog":
                exe = str(Path(work) / "sim")
                run(["iverilog", "-g2012", "-s", "memory_operand_cast_e_tb", "-o", exe, src, str(tbpath)], work)
                out = run(["vvp", exe], work)
            else:
                out = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "memory_operand_cast_e_tb", src, str(tbpath)], work)
        actual = rows(out)
        if actual != expected: raise RuntimeError(f"{simulator}: {actual} != {expected}")
        print(f"{simulator}: {len(actual)} rows MATCH E")

if __name__ == "__main__": main()
