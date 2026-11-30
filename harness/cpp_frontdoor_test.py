#!/usr/bin/env python3
"""Measure C gate sources through the shared C/C++23 front door.

The source is read from harness/c_cases.json once. Each selected source is
compiled as C++23, extracted once as C and once as C++, and both envelopes are
run by the shared c-torture-run executable. A common MATCH requires equal model
values and the C++ native return value recorded by the row.
"""

from __future__ import print_function

import argparse
import base64
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "harness" / "c_cases.json"
EXTRACT = ROOT / "extractors" / "c" / "extract.py"
RUNNER = ROOT / ".lake" / "build" / "bin" / "c-torture-run"


def source_bytes(row):
    if "source" in row:
        return row["source"].encode()
    return base64.b64decode(row["source_base64"])


def invoke(command, *, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout,
                          check=False)


def model_value(result):
    match = re.search(r"(?m)^ok\t(-?\d+)$", result.stdout)
    return int(match.group(1)) if match else None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--id", action="append", dest="ids",
                        help="measure only this case, repeatable")
    args = parser.parse_args()
    rows = json.loads(CASES.read_text(encoding="utf-8"))
    if args.ids:
        wanted = set(args.ids)
        rows = [row for row in rows if row["id"] in wanted]
        missing = wanted - {row["id"] for row in rows}
        if missing:
            parser.error("unknown case id(s): " + ", ".join(sorted(missing)))
    clang = os.environ.get("LEAN_C_CLANG", "clang")
    clangxx = os.environ.get("LEAN_C_CLANGXX", "clang++")
    if not RUNNER.exists():
        parser.error("build c-torture-run before measuring the front door")
    accepted = []
    common = []
    with tempfile.TemporaryDirectory(prefix="cpp-frontdoor-") as directory:
        work = Path(directory)
        for index, row in enumerate(rows):
            source = work / (str(index) + ".c")
            source.write_bytes(source_bytes(row))
            native = work / (str(index) + ".out")
            compiled = invoke([
                clangxx, "--no-default-config", "-x", "c++", "-std=c++23",
                "-O0", "-g", "-D_FORTIFY_SOURCE=0",
                "-fno-strict-aliasing", str(source), "-o", str(native)])
            if compiled.returncode != 0:
                continue
            native_run = invoke([str(native)], timeout=30)
            if native_run.returncode < 0:
                continue
            accepted.append(row["id"])
            c_envelope = work / (str(index) + ".c.json")
            cpp_envelope = work / (str(index) + ".cpp.json")
            c_extract = invoke(["python3", str(EXTRACT), "--lang", "c",
                                "-o", str(c_envelope), str(source)])
            cpp_extract = invoke(["python3", str(EXTRACT), "--lang", "c++",
                                  "-o", str(cpp_envelope), str(source)])
            if c_extract.returncode != 0 or cpp_extract.returncode != 0:
                continue
            c_run = invoke([str(RUNNER), "--single", str(c_envelope), "4096"])
            cpp_run = invoke([str(RUNNER), "--single", str(cpp_envelope), "4096"])
            c_value = model_value(c_run)
            cpp_value = model_value(cpp_run)
            expected = row.get("return_value")
            if (c_value is not None and c_value == cpp_value and
                    (expected is None or native_run.returncode == expected % 256)):
                common.append(row["id"])
    print("C++23 accepted: %d/%d" % (len(accepted), len(rows)))
    print("shared-model/native common MATCH: %d" % len(common))
    print("accepted ids: %s" % ", ".join(accepted))
    print("common MATCH ids: %s" % ", ".join(common))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
