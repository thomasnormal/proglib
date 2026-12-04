#!/usr/bin/env python3
"""Source-derived C++23 constexpr-member and typedef-sizeof rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("typedef-sizeof", "#include <cstdint>\nusing U=uint32_t; int main(){return sizeof(U)==4?0:1;}", 3, "C++ type-trait semantics are not converted"),
    ("static-constexpr-member", "#include <cstdint>\nstruct C{static constexpr uint32_t k=7;}; int main(){return C::k==7?0:1;}", 2, "unsupported C++ record child 'VarDecl'"),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-constexpr-") as directory:
        work = Path(directory)
        for i, (name, source, expected_code, refusal) in enumerate(CASES):
            path = work / (str(i) + ".cpp")
            path.write_text(source, encoding="utf-8")
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(i) + "." + suffix)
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
            if result.returncode != expected_code or refusal not in result.stdout + result.stderr:
                raise SystemExit(name + ": unexpected model result or missing refusal\n" + result.stdout + result.stderr)
    print("C++ constexpr/sizeof rows: 2 loud refusals, native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
