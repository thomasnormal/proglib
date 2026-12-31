#!/usr/bin/env python3
"""Receipt for refusing severity-task arguments until they are evaluated."""

from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "severity_argument_sideeffect_refuse.sv"
ENVELOPE = HERE / "severity_argument_sideeffect_refuse.sv.json"


def run(command):
    result = subprocess.run(command, cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "severity_argument_sideeffect_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: SysCall:$error:side-effect is a named refusal")
    print("reason: argument evaluation can execute a side-effecting function")


if __name__ == "__main__":
    main()
