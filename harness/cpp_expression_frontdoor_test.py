#!/usr/bin/env python3
"""Source-derived C++ expression rows for the shared C++23 front door."""

from __future__ import print_function

import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("static-cast", "#include <cstdint>\nuint32_t f(std::size_t c){return static_cast<uint32_t>(c+7);} int main(){return f(1)==8?0:1;}", 0),
    ("functional-cast", "#include <cstdint>\nstd::size_t f(uint32_t x){return std::size_t(x)*3;} int main(){return f(2)==6?0:1;}", 0),
    ("postfix-value", "#include <cstdint>\nuint32_t f(uint32_t x){uint32_t y=x; uint32_t z=y++; return z+y;} int main(){return f(4)==9?0:1;}", 0),
    ("chained-assignment", "#include <cstdint>\nuint32_t f(uint32_t x){uint32_t y,z; y=z=x; return y+z;} int main(){return f(3)==6?0:1;}", 0),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def model_value(payload):
    match = re.search(r'"value": "(-?\d+)"', payload)
    return int(match.group(1)) if match else None


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-expr-") as directory:
        work = Path(directory)
        for i, (name, source, expected) in enumerate(CASES):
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
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            if any(item.returncode != 0 for item in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            if name == "chained-assignment":
                if result.returncode != 3:
                    raise SystemExit(name + ": expected loud refusal")
            else:
                if result.returncode != 0 or model_value(result.stdout) != expected:
                    raise SystemExit(name + ": expected MATCH\n" + result.stdout + result.stderr)
    print("C++ expression rows: 3 source-derived MATCH, 1 loud REFUSE; native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
