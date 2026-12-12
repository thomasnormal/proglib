#!/usr/bin/env python3
"""Receipt for parameter-dependent inside's named refusal."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "inside_default_point_refuse.sv"
ENVELOPE = HERE / "inside_default_point_refuse.sv.json"


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=300)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "inside_default_point_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("committed envelope is stale")
    output = run(["python3", "harness/sv/diff_test2.py",
                  "--case", "inside_default_point_refuse", "--backend", "run2",
                  "--sim", "auto", "--no-xcheck"])
    expected = [
        "SIMULATOR xrun: TOOL:\txrun(64)\t24.03-s004",
        "SIMULATOR iverilog: Icarus Verilog version 13.0",
        "inside_default_point_refuse REFUSED (loud: InsideExpression:default-point",
        "1 loud refusal(s)",
    ]
    for marker in expected:
        if marker not in output:
            raise RuntimeError(f"missing receipt marker {marker!r}\n{output}")
    print(output, end="")


if __name__ == "__main__":
    main()
