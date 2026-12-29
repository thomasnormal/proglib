#!/usr/bin/env python3
"""Source-derived C++23 two-dimensional array rows for the front door."""

from __future__ import print_function

import os
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("matrix-index-read", "int main(){ int a[2][3]={{1,2,3},{4,5,6}}; return a[1][2]==6?0:1; }", 0, None),
    ("matrix-row-pointer-read", "int main(){ int a[2][3]={{1,2,3},{4,5,6}}; int (*p)[3]=a; return p[1][0]==4?0:1; }", 0, None),
    ("matrix-row-address-read", "int main(){ int a[2][3]={{1,2,3},{4,5,6}}; int (*p)[3]=&a[0]; return p[0][2]==3?0:1; }", 0, None),
    ("matrix-row-decay-read", "int main(){ int a[2][3]={{1,2,3},{4,5,6}}; int *p=a[0]; return p[2]==3?0:1; }", 0, None),
    ("matrix-flat-pointer-read", "int main(){ int a[2][3]={{1,2,3},{4,5,6}}; int *p=&a[0][0]; return *(p+4)==5?0:1; }", 3, "outOfBounds"),
    ("matrix-zero-initialized-read", "int main(){ int a[2][3]={}; return a[1][2]==0?0:1; }", 0, None),
    ("matrix-index-write", "int main(){ int a[2][3]={{0,0,0},{0,0,0}}; a[1][1]=9; return a[1][1]==9?0:1; }", 0, None),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    matches = []
    refusals = []
    with tempfile.TemporaryDirectory(prefix="cpp-2d-array-wall-") as directory:
        work = Path(directory)
        for i, (name, source, expected_code, refusal) in enumerate(CASES):
            path = work / (str(i) + ".cpp")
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
            # The flat-pointer row is specified as undefined by [expr.add].
            # Run the model-only front door for that row so a native compiler's
            # incidental return value cannot turn the correct UB verdict into
            # a comparison DIVERGE.
            compare_flags = [] if refusal == "outOfBounds" else ["--compare"]
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", *compare_flags,
                          "--json"])
            if any(item.returncode != 0 for item in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            if result.returncode != expected_code:
                raise SystemExit(name + ": unexpected front-door result\n" +
                                 result.stdout + result.stderr)
            if refusal:
                if refusal not in result.stdout + result.stderr:
                    raise SystemExit(name + ": refusal reason missing\n" +
                                     result.stdout + result.stderr)
                if refusal == "outOfBounds":
                    payload = json.loads(result.stdout)
                    model = payload.get("model", {})
                    if payload.get("verdict") != "REFUSE" or not model.get("reported_ub"):
                        raise SystemExit(name + ": expected explicit UB verdict\n" +
                                         result.stdout + result.stderr)
                refusals.append(name)
            else:
                matches.append(name)
    print("C++ 2D-array wall: %d/%d source-derived MATCH, %d loud REFUSE; native O0/O2/ASan+UBSan agree" %
          (len(matches), len(CASES), len(refusals)))
    print("MATCH rows: " + ", ".join(matches))
    print("REFUSE rows: " + ", ".join(refusals))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
