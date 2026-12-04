#!/usr/bin/env python3
"""Source-derived C++23 namespace execution row for the shared front door."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-namespace-") as directory:
        work = Path(directory)
        cases = {
            "qualified-function": "namespace n { int f(int x){ return x+1; } } int main(){ return n::f(2)==3?0:1; }",
            "nested": "namespace a { namespace b { int f(){return 1;} } } int main(){return a::b::f()!=1;}",
            "anonymous": "namespace { int f(){return 1;} } int main(){return f()!=1;}",
            "alias": "namespace a { int x=1; } namespace b=a; int main(){return b::x!=1;}",
            "using-directive": "namespace a { int x=1; } using namespace a; int main(){return x!=1;}",
            "empty": "namespace a {} int main(){return 0;}",
        }
        for name, source in cases.items():
            path = work / (name + ".cpp")
            path.write_text(source, encoding="utf-8")
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (name + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = subprocess.run(flags + [str(path), "-o", str(binary)],
                                          capture_output=True, text=True, timeout=90)
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native = subprocess.run([str(binary)], capture_output=True,
                                        text=True, timeout=30)
                if native.returncode:
                    raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = subprocess.run(
                [str(LEANC), "--lang", "c++", str(path), "--cache", str(work / "cache"),
                 "--fuel", "4096", "--compare", "--json"],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            if "C++ namespace declarations are not converted" not in result.stdout + result.stderr:
                raise SystemExit(name + ": expected loud refusal\n" + result.stdout + result.stderr)
    print("C++ namespace wall: 6/6 source-derived REFUSE, native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
