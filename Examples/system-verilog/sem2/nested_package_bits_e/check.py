#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def run(cmd, cwd=ROOT):
    result = subprocess.run(cmd, cwd=cwd, text=True,
                            stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=120)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def rows(text):
    return [line.split()[1:] for line in text.splitlines()
            if line.startswith("ROW ")]


def main():
    envelope = HERE / "nested_package_bits_e.sv.json"
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "nested_package_bits_e", "-o", generated.name,
             str((HERE / "nested_package_bits_e.sv").relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    expected = [["q=10100101"]]
    print("extractor: envelope regenerates byte-identically")
    print("E: LOADS and row MATCH: q=10100101")

    tb = HERE / "nested_package_bits_e_tb.sv"
    with tempfile.TemporaryDirectory(prefix="sv-e-nested-package-bits-") as work:
        exe = str(Path(work) / "sim")
        run(["iverilog", "-g2012", "-s", "nested_package_bits_e_tb",
             "-o", exe, str(HERE / "nested_package_bits_e.sv"), str(tb)],
            work)
        actual = rows(run(["vvp", exe], work))
    if actual != expected:
        raise RuntimeError(f"Icarus Verilog 13.0: {actual} != {expected}")
    print("Icarus Verilog 13.0: 1 row MATCH E")

    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-xcelium-nested-package-bits-") as work:
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                               "-top", "nested_package_bits_e_tb",
                               str(HERE / "nested_package_bits_e.sv"), str(tb)],
                              work))
        if actual != expected:
            raise RuntimeError(f"Xcelium 24.03-s004: {actual} != {expected}")
        print("Xcelium 24.03-s004: 1 row MATCH E")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
