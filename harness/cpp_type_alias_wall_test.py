#!/usr/bin/env python3
"""Source-derived C++23 type-alias and deduction wall rows.

The rows exercise parser-owned declarations through the shared C++ front door.
They do not change C++ semantics or claim a C++ execution theorem.
"""

from __future__ import print_function

import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("using-alias", "using U=unsigned; int main(){U x=7; return x-7;}", "REFUSE"),
    ("typedef-alias", "typedef unsigned U; int main(){U x=7; return x-7;}", "MATCH"),
    ("decltype-alias", "int main(){int x=7; decltype(x) y=x; return y-7;}", "REFUSE"),
    ("auto-deduced", "int main(){auto x=7; return x-7;}", "REFUSE"),
]


def run(command, *, cwd=ROOT, timeout=120):
    return subprocess.run(command, cwd=str(cwd), capture_output=True,
                          text=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-type-alias-wall-",
                                      dir=os.environ.get("TMPDIR")) as directory:
        work = Path(directory)
        for index, (name, source, expected) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native = run([str(binary)], timeout=30)
                if native.returncode != 0:
                    raise SystemExit(name + ": native result disagrees")
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            if not result.stdout.strip():
                raise SystemExit(name + ": front door produced no JSON\n" + result.stderr)
            record = json.loads(result.stdout)
            verdict = record.get("verdict")
            if verdict != expected:
                raise SystemExit(name + ": expected " + expected + ", got " +
                                 str(verdict) + "\n" + result.stdout + result.stderr)
            if expected == "REFUSE" and not record.get("evidence", {}).get("model", {}).get("detail"):
                raise SystemExit(name + ": refusal reason is missing")
    print("C++ type-alias wall: 1 MATCH, 3 loud REFUSE; native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
