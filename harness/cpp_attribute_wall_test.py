#!/usr/bin/env python3
"""Source-derived C++23 declaration and statement-attribute wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"

CASES = [
    ("likely-statement", "int main(){ int x=3; if(x) [[likely]] return 0; return 1; }", None),
    ("unlikely-statement", "int main(){ int x=3; if(x) [[unlikely]] return 0; return 1; }", None),
    ("gnu-unused-declaration", "__attribute__((unused)) int x; int main(){return 0;}",
     "out of tier: Unsupported"),
    ("maybe-unused-declaration", "[[maybe_unused]] int x; int main(){return 0;}",
     "out of tier: Unsupported"),
    ("aligned-declaration", "__attribute__((aligned(16))) int x; int main(){return 0;}",
     "out of tier: Unsupported"),
    ("gnu-namespace-attribute", "[[gnu::unused]] int x; int main(){return 0;}",
     "out of tier: Unsupported"),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), capture_output=True,
                          text=True, timeout=timeout)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-attribute-wall-") as directory:
        work = Path(directory)
        matches = refusals = 0
        for index, (name, source, refusal) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            native = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native.append(run([str(binary)], timeout=30))
            if any(result.returncode != 0 for result in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            expected_code = 3 if refusal else 0
            if result.returncode != expected_code:
                raise SystemExit(name + ": unexpected front-door result\n" +
                                 result.stdout + result.stderr)
            if refusal and refusal not in result.stdout + result.stderr:
                raise SystemExit(name + ": missing refusal reason\n" +
                                 result.stdout + result.stderr)
            if refusal:
                refusals += 1
            else:
                matches += 1
    print("C++ attribute wall: %d/%d MATCH, %d loud REFUSE; native O0/O2/ASan+UBSan agree" %
          (matches, len(CASES), refusals))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
