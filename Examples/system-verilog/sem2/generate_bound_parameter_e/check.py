#!/usr/bin/env python3
"""Receipt for a bound checker with generated parameter-sized state."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "generate_bound_parameter_e.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")


def run(command):
    process = subprocess.run(command, cwd=ROOT, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             timeout=180, check=False)
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{process.stdout}")
    return process.stdout


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "generate_bound_parameter_source", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: bound checker and generated parameter-shaped property load")
    print("simulators: no oracle result claimed for unsupported isolated SVA")


if __name__ == "__main__":
    main()
