#!/usr/bin/env python3
"""Check generated-array ingestion without claiming runtime scheduling."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "event_multiple_write.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "event_multiple_write", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: generated always_ff array targets load through load_design_sv2")

    with tempfile.TemporaryDirectory(prefix="sv-event-multiple-write-") as work:
        executable = Path(work) / "sim"
        run(["iverilog", "-g2012", "-s", "event_multiple_write", "-o",
             str(executable), str(SOURCE)], Path(work))
    print("Icarus Verilog 13.0: elaboration succeeds")

    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-event-multiple-write-xcelium-") as work:
            run(["xrun", "-sv", "-q", "-elaborate", "-top",
                 "event_multiple_write", str(SOURCE)], Path(work))
        print("Xcelium 24.03-s004: elaboration succeeds")
    else:
        print("no Xcelium result: xrun unavailable")

    print("No scheduling or runtime result is claimed by this receipt.")


if __name__ == "__main__":
    main()
