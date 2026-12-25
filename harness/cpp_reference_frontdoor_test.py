#!/usr/bin/env python3
"""Differential boundary rows for C++ reference types on the shared front door."""

from __future__ import print_function

import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "extractors" / "c" / "extract.py"
RUNNER = ROOT / ".lake" / "build" / "bin" / "c-torture-run"
CASES = [
    ("reference-parameter", "int inc(int &x){ return ++x; } int main(){ int x=2; return inc(x)==3 ? 0 : 1; }", "REFUSE"),
    ("reference-local", "int main(){ int x=2; int &r=x; r++; return x==3 ? 0 : 1; }", "MATCH"),
    ("reference-return", "int &pick(int &x){ return x; } int main(){ int x=2; pick(x)=3; return x==3 ? 0 : 1; }", "REFUSE"),
    ("reference-global-return", "int g=2; int &pick(){ return g; } int main(){ return g==2 ? 0 : 1; }", "REFUSE"),
]


def run(command, *, timeout=90, env=None):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, env=env,
                          check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    if not RUNNER.exists():
        raise SystemExit("build c-torture-run before measuring references")
    results = []
    with tempfile.TemporaryDirectory(prefix="cpp-reference-") as directory:
        work = Path(directory)
        for index, (name, source, expected) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            native = []
            for opt, suffix in (("-O0", "o0"), ("-O2", "o2"),
                                ("-O0", "san")):
                executable = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", opt,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address",
                              "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(executable)])
                if compiled.returncode != 0:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native.append(run([str(executable)], timeout=30))
            envelope = work / (str(index) + ".json")
            extracted = run(["python3", str(EXTRACT), "--lang", "c++",
                             "-o", str(envelope), str(path)])
            if extracted.returncode != 0:
                raise SystemExit(name + ": extraction failed\n" + extracted.stderr)
            model = run([str(RUNNER), "--single", str(envelope), "4096"])
            model_text = model.stdout + model.stderr
            if expected == "MATCH":
                if "ok\t0" not in model_text:
                    raise SystemExit(name + ": expected model MATCH value 0, got " + model_text)
            elif "unsupported\t" not in model_text:
                raise SystemExit(name + ": expected loud REFUSE, got " + model_text)
            if native[0].returncode != native[1].returncode or native[2].returncode != 0:
                raise SystemExit(name + ": native C++23 O0/O2/sanitizer disagreement")
            results.append(name)
    print("C++ reference rows: local MATCH, parameter/return/global-return REFUSE; native O0/O2/UBSan+ASan agree")
    print("source-derived rows: " + ", ".join(results))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
