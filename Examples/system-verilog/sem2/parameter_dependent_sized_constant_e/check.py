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
    source = HERE / "parameter_dependent_sized_constant_e.sv"
    envelope = HERE / (source.name + ".json")
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "parameter_dependent_sized_constant_e", "-o", generated.name,
             str(source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    expected = [["q1=0", "q2=10", "q4=1010"]]
    print("extractor: envelope regenerates byte-identically")
    print("E: D=1, D=2, D=4 rows MATCH q1=0 q2=10 q4=1010")

    tb = HERE / "parameter_dependent_sized_constant_e_tb.sv"
    for sim in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-e-parameter-sized-constant-") as work:
            if sim == "iverilog":
                exe = str(Path(work) / "sim")
                run(["iverilog", "-g2012", "-s",
                     "parameter_dependent_sized_constant_e_tb", "-o", exe,
                     str(source), str(tb)], work)
                actual = rows(run(["vvp", exe], work))
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "parameter_dependent_sized_constant_e_tb",
                                   str(source), str(tb)], work))
        if actual != expected:
            raise RuntimeError(f"{sim}: {actual} != {expected}")
        print(f"{sim}: 1 row MATCH E")


if __name__ == "__main__":
    main()
