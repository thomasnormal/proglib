#!/usr/bin/env python3
"""Differential rows for Clang-resolved C++ direct and overloaded calls."""

from __future__ import print_function

import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "extractors" / "c" / "extract.py"
RUNNER = ROOT / ".lake" / "build" / "bin" / "c-torture-run"
CASES = [
    ("call-direct", "int f(int x){return x+2;} int main(){return f(3)==5?0:1;}", 0,
     "MATCH"),
    ("call-overload", "int f(int x){return 1;} long f(long x){return 2;} int main(){return f(3)==1?0:1;}", 0,
     "C++ direct call has no C++ call rule"),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    if not RUNNER.exists():
        raise SystemExit("build c-torture-run before measuring calls")
    matches = []
    refusals = []
    with tempfile.TemporaryDirectory(prefix="cpp-call-") as directory:
        work = Path(directory)
        for index, (name, source, expected, refusal) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            envelope = work / (str(index) + ".json")
            path.write_text(source, encoding="utf-8")
            native = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                executable = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(executable)])
                if compiled.returncode != 0:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native.append(run([str(executable)], timeout=30))
            extracted = run(["python3", str(EXTRACT), "--lang", "c++",
                             "-o", str(envelope), str(path)])
            if extracted.returncode != 0:
                raise SystemExit(name + ": extraction failed\n" + extracted.stderr)
            model = run([str(RUNNER), "--single", str(envelope), "4096"])
            if refusal == "MATCH":
                if not re.search(r"(?m)^ok\t0$", model.stdout):
                    raise SystemExit(name + ": expected model MATCH\n" + model.stdout + model.stderr)
            elif refusal not in model.stdout + model.stderr:
                raise SystemExit(name + ": expected loud refusal\n" + model.stdout + model.stderr)
            if any(item.returncode != expected for item in native):
                raise SystemExit(name + ": native result disagrees")
            if refusal == "MATCH":
                matches.append(name)
            else:
                refusals.append(name)
    print("C++ call rows: %d/%d MATCH, %d loud REFUSE, O0/O2/ASan+UBSan agree" %
          (len(matches), len(CASES), len(refusals)))
    print("source-derived MATCH rows: " + ", ".join(matches))
    print("source-derived refusal rows: " + ", ".join(refusals))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
