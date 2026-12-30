"""Differential rows for arbitrary constant generate-for steps.

IEEE 1800-2023 §27.4 evaluates the step expression after binding the current
 genvar.  The fixture uses Icarus Verilog 13.0 and Xcelium 24.03-s004 as the
 simulator oracles.  Canonical E is checked by the sibling agree.lean file.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "generate_step_constant_e.sv"
ENVELOPE = SOURCE.with_suffix(SOURCE.suffix + ".json")
ZERO_SOURCE = HERE / "generate_step_zero_refuse.sv"
EXPECTED = [("1", "1", "1", "1", "1", "1")]
TB = HERE / "generate_step_constant_e_tb.sv"


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, check=True)
    return result.stdout


def rows(output):
    return [tuple(line.split()[1:]) for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    assert SOURCE.exists() and ENVELOPE.exists()
    with tempfile.NamedTemporaryFile(suffix=".json", dir="/dev/shm") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "generate_step_constant_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    with tempfile.TemporaryDirectory(prefix="sv-generate-step-", dir="/dev/shm") as work:
        work = Path(work)
        exe = work / "icarus.sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(TB)], work)
        actual = rows(run(["vvp", str(exe)], work))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus rows {actual!r} != {EXPECTED!r}")
    print("Icarus Verilog 13.0: 1 row MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-generate-step-xrun-", dir="/dev/shm") as work:
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                               "-top", "tb", str(SOURCE), str(TB)], work))
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium rows {actual!r} != {EXPECTED!r}")
        print("Xcelium 24.03-s004: 1 row MATCH")
    else:
        print("Xcelium unavailable: no oracle result claimed")

    zero = subprocess.run(["python3", "extractors/sv/extract.py", "--top",
                           "generate_step_zero_refuse", "--allow-diagnostics", "--census",
                           str(ZERO_SOURCE)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if zero.returncode != 0 or "SlangError:GenvarDuplicate" not in zero.stdout + zero.stderr:
        raise RuntimeError("zero-movement step was not retained as a named refusal")
    with tempfile.TemporaryDirectory(prefix="sv-generate-step-zero-", dir="/dev/shm") as work:
        work = Path(work)
        iv = subprocess.run(["iverilog", "-g2012", "-s", "generate_step_zero_refuse",
                             "-o", str(work / "zero.sim"), str(ZERO_SOURCE)],
                            cwd=work, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE)
        if iv.returncode == 0:
            raise RuntimeError("Icarus admitted i+=0")
        print("Icarus Verilog 13.0: i+=0 refused at elaboration")
        if shutil.which("xrun"):
            xr = subprocess.run(["xrun", "-sv", "-q", "-elaborate", "-top",
                                 "generate_step_zero_refuse", str(ZERO_SOURCE)],
                                cwd=work, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, timeout=60)
            if xr.returncode == 0:
                raise RuntimeError("Xcelium admitted i+=0")
            print("Xcelium 24.03-s004: i+=0 refused at elaboration")
    print("i+=0: extractor retains a loud duplicate-genvar refusal; semantic #guard rejects zero movement")


if __name__ == "__main__":
    main()
