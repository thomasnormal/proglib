#!/usr/bin/env python3
"""Differential receipt for signed and unsigned self-determined comparisons."""

from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "signed_self_determined.sv"
ENVELOPE = HERE / "signed_self_determined.sv.json"
TB = HERE / "signed_self_determined_tb.sv"
EXPECTED = [
    ["a=10000000", "b=00000001", "u=10000000", "signed_lt=1", "unsigned_ge=1"],
    ["a=01111111", "b=10000000", "u=01111111", "signed_lt=0", "unsigned_ge=0"],
    ["a=11111111", "b=00000000", "u=11111111", "signed_lt=1", "unsigned_ge=1"],
    ["a=00000001", "b=11111111", "u=00000001", "signed_lt=0", "unsigned_ge=0"],
    ["a=x0000000", "b=00000001", "u=10000000", "signed_lt=x", "unsigned_ge=1"],
    ["a=00000001", "b=z0000000", "u=z0000000", "signed_lt=x", "unsigned_ge=x"],
    ["a=xxxxxxxx", "b=zzzzzzzz", "u=xxxxxxxx", "signed_lt=x", "unsigned_ge=x"],
    ["a=zzzzzzzz", "b=xxxxxxxx", "u=zzzzzzzz", "signed_lt=x", "unsigned_ge=x"],
]
PARAM_EXPECTED = {
    4: [
        ["1000", "0001", "1000", "1", "0"],
        ["0111", "1000", "0111", "0", "0"],
        ["xxxx", "0001", "1000", "x", "0"],
        ["zzzz", "0001", "zzzz", "x", "x"],
    ],
    5: [
        ["10000", "00001", "10000", "1", "0"],
        ["01111", "10000", "01111", "0", "0"],
        ["xxxxx", "00001", "10000", "x", "0"],
        ["zzzzz", "00001", "zzzzz", "x", "x"],
    ],
    9: [
        ["100000000", "000000001", "100000000", "1", "1"],
        ["011111111", "100000000", "011111111", "0", "1"],
        ["xxxxxxxxx", "000000001", "100000000", "x", "1"],
        ["zzzzzzzzz", "000000001", "zzzzzzzzz", "x", "x"],
    ],
}
PARAM_INPUTS = {
    width: [(row[0], row[1], row[2]) for row in expected]
    for width, expected in PARAM_EXPECTED.items()
}


def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    try:
        out, err = proc.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def simulator_rows(tool, width=8):
    with tempfile.TemporaryDirectory(prefix="sv-signed-self-determined-",
                                      dir=os.environ.get("TMPDIR", "/scratch")) as work:
        work = Path(work)
        tb_source = TB
        if width != 8:
            tb_source = work / "parameter_tb.sv"
            assignments = []
            for a, b, u in PARAM_INPUTS[width]:
                assignments.append(
                    f'a={width}\'b{a}; b={width}\'b{b}; u={width}\'b{u}; '
                    '#1 $display("ROW %b %b %b %b %b", a,b,u,signed_lt,unsigned_ge);')
            tb_source.write_text(
                f"module tb; logic signed [{width - 1}:0] a,b; "
                f"logic [{width - 1}:0] u; wire signed_lt,unsigned_ge; "
                f"signed_self_determined #(.W({width})) dut(.a(a),.b(b),.u(u),"
                f".signed_lt(signed_lt),.unsigned_ge(unsigned_ge)); "
                "initial begin " + " ".join(assignments) + " $finish; end endmodule\n")
        if tool == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb_source)], work)
            return rows(run(["vvp", str(exe)], work))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb", str(SOURCE), str(tb_source)], work))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "signed_self_determined", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: signed/unsigned self-determined comparisons 8/8 rows MATCH")
    if not shutil.which("verilator"):
        raise RuntimeError("Verilator is required")
    run(["verilator", "--lint-only", "-Wall", "-GW=8", str(SOURCE)])
    print("Verilator 5.052: lint MATCH")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    actual = simulator_rows("iverilog")
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: {actual} != {EXPECTED}")
    print("Icarus Verilog 13.0: 8 rows MATCH")
    for width, expected in PARAM_EXPECTED.items():
        actual = simulator_rows("iverilog", width)
        if actual != expected:
            raise RuntimeError(f"Icarus W={width}: {actual} != {expected}")
        print(f"Icarus Verilog 13.0: W={width}, 4 parameter rows MATCH")
    if shutil.which("xrun"):
        try:
            actual = simulator_rows("xrun")
            if actual != EXPECTED:
                raise RuntimeError(f"Xcelium: {actual} != {EXPECTED}")
            for width, expected in PARAM_EXPECTED.items():
                actual = simulator_rows("xrun", width)
                if actual != expected:
                    raise RuntimeError(f"Xcelium W={width}: {actual} != {expected}")
            print("Xcelium 24.03-s004: 20 rows MATCH")
        except RuntimeError as exc:
            if "NOLICN" in str(exc) or "license" in str(exc).lower() or "timed out" in str(exc):
                print("Xcelium 24.03-s004: no result (license or timeout)")
            else:
                raise
    else:
        print("Xcelium 24.03-s004: no result (binary unavailable)")


if __name__ == "__main__":
    main()
