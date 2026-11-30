#!/usr/bin/env python3
"""Source-derived C++23 signature and declaration-attribute rows."""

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
    ("void-pointer-parameter", "int read(void *p){ return p != 0 ? 0 : 1; } int main(){ int x=1; return read(&x); }", 0),
    ("noinline-declaration", "__attribute__((noinline)) int f(){ return 0; } int main(){ return f(); }", 0),
    ("noreturn-declaration", "[[noreturn]] void die(){ __builtin_abort(); } int main(){ return 0; }", 0),
    ("inline-definition", "inline int inc(int x){ return x + 1; } int main(){ return inc(1) - 2; }", 0),
    ("static-inline-definition", "static inline int twice(int x){ return x + x; } int main(){ return twice(2) - 4; }", 0),
    ("always-inline-declaration", "__attribute__((always_inline)) inline int inc(int x){ return x + 1; } int main(){ return inc(2) - 3; }", 0),
    ("cold-declaration", "__attribute__((cold)) int inc(int x){ return x + 1; } int main(){ return inc(2) - 3; }", 0),
    ("void-pointer-result", "void *identity(void *p){ return p; } int main(){ int x=1; void *p=&x; return p==&x?0:1; }", 0),
    ("constexpr-declaration", "constexpr int inc(int x){ return x + 1; } int main(){ return inc(2) - 3; }", 0),
    ("static-member-call", "struct S{ static unsigned f(unsigned x){ return x+1; } }; int main(){ return S::f(2)==3?0:1; }", 0),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def value(result):
    match = re.search(r"(?m)^ok\t(-?\d+)$", result.stdout)
    return int(match.group(1)) if match else None


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    matches = []
    with tempfile.TemporaryDirectory(prefix="cpp-signature-") as directory:
        work = Path(directory)
        for i, (name, source, expected) in enumerate(CASES):
            path, envelope = work / (str(i) + ".cpp"), work / (str(i) + ".json")
            path.write_text(source, encoding="utf-8")
            native = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(i) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native.append(run([str(binary)], timeout=30))
            extracted = run(["python3", str(EXTRACT), "--lang", "c++",
                             "-o", str(envelope), str(path)])
            if extracted.returncode:
                raise SystemExit(name + ": extraction failed\n" + extracted.stderr)
            model = run([str(RUNNER), "--single", str(envelope), "4096"])
            if value(model) != expected or any(item.returncode != expected for item in native):
                raise SystemExit(name + ": model/native disagreement")
            matches.append(name)
    print("C++ signature rows: %d/%d source-derived MATCH, O0/O2/ASan+UBSan agree" %
          (len(matches), len(CASES)))
    print("source-derived rows: " + ", ".join(matches))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
