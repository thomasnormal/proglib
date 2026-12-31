#!/usr/bin/env python3
"""Icarus/Xcelium rows for state-preserving and terminating system tasks."""

from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CASES = (
    ("display_cond", ("tb.dut fire=1", "q=1", "q=0")),
    ("display_event", ("event-display", "q=1")),
    ("fatal_not_reached", ("q=1",)),
    ("fatal_reached", ("simulation-only termination",)),
    ("fatal_after", ("stop 1",)),
)


def run(command, cwd=ROOT, env=None, check=True):
    result = subprocess.run(
        command, cwd=cwd, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180,
    )
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def iverilog_row(name):
    source = HERE / f"{name}.sv"
    with tempfile.TemporaryDirectory(prefix=f"sv-system-task-{name}-") as tmp:
        exe = Path(tmp) / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(source)])
        result = run(["vvp", str(exe)], check=False)
        if name not in {"fatal_reached", "fatal_after"} and result.returncode:
            raise RuntimeError(f"{name}: Icarus exited {result.returncode}\n{result.stdout}")
        return result


def xcelium_row(name):
    source = HERE / f"{name}.sv"
    env = os.environ.copy()
    licenses = "5280@10.7.170.189,5280@10.7.135.9,5280@10.7.157.167"
    env["CDS_LIC_FILE"] = licenses
    env["LM_LICENSE_FILE"] = licenses
    return run(
        [
            "/opt/cadence/installs/XCELIUM2403/tools/bin/64bit/xrun",
            "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", str(source),
        ],
        env=env, check=False,
    )


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    for name, needles in CASES:
        for simulator, runner in (("Icarus 13.0", iverilog_row),
                                  ("Xcelium 24.03-s004", xcelium_row)):
            result = runner(name)
            output = result.stdout
            if any(needle not in output for needle in needles):
                raise RuntimeError(f"{name} {simulator}: missing row\n{output}")
            if name in {"fatal_reached", "fatal_after"} and "fatal" not in output.lower():
                raise RuntimeError(f"{name} {simulator}: no termination report\n{output}")
            if name == "fatal_after" and "AFTER" in output:
                raise RuntimeError(f"{name} {simulator}: statement after $fatal executed\n{output}")
            print(f"{name} {simulator}: MATCH")
    print("severity tasks preserve state; reached termination tasks return a named result")


if __name__ == "__main__":
    main()
