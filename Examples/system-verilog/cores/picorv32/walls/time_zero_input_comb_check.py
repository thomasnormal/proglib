#!/usr/bin/env python3
"""Check the canonical-E time-zero wall (an obligation since issue 13) against both pinned simulators."""

from pathlib import Path
import hashlib
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
SOURCE = HERE / "time_zero_input_comb.sv"
TB = HERE / "time_zero_input_comb_tb.sv"
ENVELOPE = HERE / "time_zero_input_comb.sv.json"
NO_INPUT_ENVELOPE = HERE / "time_zero_comb_no_input.sv.json"
EXPECTED = ["ROW first=1 second=x"]


def run(command: list[str], cwd: Path) -> str:
    result = subprocess.run(
        command,
        cwd=cwd,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
        timeout=180,
    )
    if result.returncode:
        raise RuntimeError("command failed: %s\n%s" % (" ".join(command), result.stdout))
    return result.stdout


def rows(output: str) -> list[str]:
    return [line.strip() for line in output.splitlines() if line.startswith("ROW ")]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_rows(simulator: str) -> list[str]:
    with tempfile.TemporaryDirectory(prefix="sv-time-zero-input-comb-") as work:
        directory = Path(work)
        if simulator == "iverilog":
            executable = directory / "sim"
            run(["iverilog", "-g2012", "-s", "time_zero_input_comb_tb",
                 "-o", str(executable), str(SOURCE), str(TB)], directory)
            return rows(run(["vvp", str(executable)], directory))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "time_zero_input_comb_tb", str(SOURCE), str(TB)], directory))


def main() -> int:
    e_output = run(["lake", "env", "lean", str(HERE / "time_zero_input_comb_probe.lean")], ROOT)
    if e_output.strip():
        raise RuntimeError("canonical-E probe emitted unexpected output:\n" + e_output)
    e_output = run(["lake", "env", "lean", str(HERE / "time_zero_comb_no_input_probe.lean")], ROOT)
    if e_output.strip():
        raise RuntimeError("canonical-E no-input probe emitted unexpected output:\n" + e_output)
    print("canonical E: both bodies load with Schedule:input-edge; the retained loader keeps the exact Event:time-zero refusal")

    if shutil.which("iverilog") is None or shutil.which("vvp") is None:
        raise RuntimeError("Icarus Verilog 13.0 is required")
    iverilog_version = run(["iverilog", "-V"], ROOT)
    if "Icarus Verilog version 13.0" not in iverilog_version:
        raise RuntimeError("unexpected Icarus version:\n" + iverilog_version)
    if shutil.which("xrun") is None:
        raise RuntimeError("Xcelium 24.03-s004 is required")
    xrun_version = run(["xrun", "-version"], ROOT)
    if "24.03-s004" not in xrun_version:
        raise RuntimeError("unexpected Xcelium version:\n" + xrun_version)

    actual_iverilog = source_rows("iverilog")
    if actual_iverilog != EXPECTED:
        raise RuntimeError("Icarus rows: %r" % actual_iverilog)
    print("Icarus Verilog 13.0 (s20250103-64-gdad78d525): 1 row MATCH")

    actual_xrun = source_rows("xrun")
    if actual_xrun != EXPECTED:
        raise RuntimeError("Xcelium rows: %r" % actual_xrun)
    print("Xcelium 24.03-s004: 1 row MATCH")

    print("source SHA-256: " + sha256(SOURCE))
    print("envelope SHA-256: " + sha256(ENVELOPE))
    print("no-input envelope SHA-256: " + sha256(NO_INPUT_ENVELOPE))
    print("wall: closed by issue 13 (the startup refusal is a schedule detector; status not established)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
