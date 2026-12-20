#!/usr/bin/env python3
"""Compare the source-shaped @* memory read with pinned simulators."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "harness/sv"))
from xcelium_probe import probe_xcelium  # noqa: E402

EXPECTED = [
    ["first", "0", "00", "00", "00000000", "xxxxxxxx"],
    ["write2", "1", "10", "00", "10100101", "xxxxxxxx"],
    ["read2", "1", "10", "10", "10100101", "10100101"],
    ["read1", "1", "10", "01", "10100101", "xxxxxxxx"],
    ["write1", "1", "01", "01", "00111100", "00111100"],
    ["read1_after", "1", "01", "01", "00111100", "00111100"],
    ["readx", "1", "01", "xx", "00111100", "xxxxxxxx"],
    ["readz", "1", "01", "zz", "00111100", "xxxxxxxx"],
    ["read3", "1", "01", "11", "00111100", "xxxxxxxx"],
]

_XCELIUM_LICENSE_DIAGNOSTIC = re.compile(
    r"(?im)^\s*(?:xrun|xmsim)\s*:\s*\*(?:E|F),NOLICN:"
)
_LICENSE_CLASSIFIER_POSITIVES = (
    "xrun: *E,NOLICN: license checkout failed",
    "xmsim: *F,NOLICN: no license server",
)
_LICENSE_CLASSIFIER_REGRESSIONS = (
    "xrun: *E,FILE: license_nolicn.sv",
    "xrun: *E,FILE: checkout_nolicn.tmp",
    "xmsim: *E,NAME: NOLICN_FILE",
    "xmsim: *E,FILE: licensing_error.sv",
    "xrun: *E,NOLICN : unrelated diagnostic",
)


def is_xcelium_license_diagnostic(output):
    return _XCELIUM_LICENSE_DIAGNOSTIC.search(output) is not None


def check_license_classifier_regressions():
    for output in _LICENSE_CLASSIFIER_POSITIVES:
        if not is_xcelium_license_diagnostic(output):
            raise RuntimeError(f"license diagnostic not recognized: {output}")
    for output in _LICENSE_CLASSIFIER_REGRESSIONS:
        if is_xcelium_license_diagnostic(output):
            raise RuntimeError(f"license classifier collision: {output}")


def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    try:
        out, err = proc.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out, err


def rows(output):
    answer = []
    for line in output.splitlines():
        if not line.startswith("ROW "):
            continue
        fields = line.split()
        answer.append([fields[1]] + [x.split("=", 1)[1] for x in fields[2:]])
    return answer


def source_rows(simulator):
    sources = [str(HERE / "always_star_memory_read_e.sv"),
               str(HERE / "always_star_memory_read_e_tb.sv")]
    with tempfile.TemporaryDirectory(prefix="sv-e-always-star-memory-") as work:
        if simulator == "iverilog":
            exe = str(Path(work) / "sim")
            run(["iverilog", "-g2012", "-s", "always_star_memory_read_e_tb",
                 "-o", exe] + sources, work)
            output, _ = run(["vvp", exe], work)
        else:
            output, _ = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                             "-top", "always_star_memory_read_e_tb"] + sources, work)
    return rows(output)


def main():
    check_license_classifier_regressions()
    source = HERE / "always_star_memory_read_e.sv"
    envelope = source.with_suffix(source.suffix + ".json")
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "always_star_memory_read_e", "-o", generated.name,
             str(source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "build",
         "Examples.«system-verilog».sem2.always_star_memory_read_e.agree"])
    print("extractor: envelope regenerates byte-identically")
    print("E source-shaped @* memory read admission: PASS")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    version, err = run(["iverilog", "-V"])
    print((version + err).splitlines()[0])
    simulators = ["iverilog"]
    if shutil.which("xrun"):
        status, details = probe_xcelium()
        print(details)
        if status == 0:
            version, err = run(["xrun", "-version"])
            print((version + err).strip())
            simulators.append("xrun")
        elif status == 77:
            print("no Xcelium result: explicit license refusal")
        else:
            raise RuntimeError("Xcelium readiness probe failed")
    else:
        print("no Xcelium result: xrun unavailable")
    for simulator in simulators:
        actual = source_rows(simulator)
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: expected {EXPECTED}, got {actual}")
        print(f"{simulator}: {len(actual)} rows MATCH source")


if __name__ == "__main__":
    main()
