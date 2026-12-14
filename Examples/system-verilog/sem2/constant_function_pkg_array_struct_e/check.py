#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [["0", "0"], ["f", "f"], ["x", "x"], ["z", "z"]]


def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    source = HERE / "constant_function_pkg_array_struct_e.sv"
    envelope = HERE / (source.name + ".json")
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "constant_function_pkg_array_struct_e", "-o", generated.name,
             str(source)])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(envelope)])
    refusal = ("localparam 'P_OK': constant function 'all_aligned': "
               "signal 'P_TBL' in a constant context")
    if refusal not in census:
        raise RuntimeError("missing exact canonical-E refusal:\n" + census)
    print("extractor: envelope regenerates byte-identically")
    print("E: REFUSED " + refusal)

    if shutil.which("iverilog"):
        with tempfile.TemporaryDirectory(prefix="sv-constant-function-pkg-array-iverilog-") as work:
            result = subprocess.run(
                ["iverilog", "-g2012", "-s", "constant_function_pkg_array_struct_e_tb",
                 "-o", str(Path(work) / "sim"), str(source),
                 str(HERE / "constant_function_pkg_array_struct_e_tb.sv")],
                cwd=work, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, timeout=180)
        if result.returncode == 0:
            raise RuntimeError("Icarus unexpectedly accepted package-array member syntax")
        print("Icarus Verilog 13.0: source syntax refused, no oracle result claimed")

    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-constant-function-pkg-array-xcelium-") as work:
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                          "constant_function_pkg_array_struct_e_tb", str(source),
                          str(HERE / "constant_function_pkg_array_struct_e_tb.sv")], work)
        if rows(output) != EXPECTED:
            raise RuntimeError(f"Xcelium: {rows(output)} != {EXPECTED}")
        print("Xcelium 24.03-s004: four source rows MATCH")


if __name__ == "__main__":
    main()
