#!/usr/bin/env python3
"""Source-derived C++23 numeric and pointer-cast rows for the front door."""

from __future__ import print_function

import os
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("numeric-static-cast", "int main(){ int x=-3; unsigned u=static_cast<unsigned>(x); return u==static_cast<unsigned>(-3)?0:1; }", "MATCH"),
    ("numeric-functional-cast", "int main(){ int x=7; long y=long(x); return y==7?0:1; }", "MATCH"),
    ("pointer-static-cast", "struct S{int x;}; int main(){ S s{4}; void *p=static_cast<void*>(&s); return static_cast<S*>(p)->x==4?0:1; }", "C++ static or functional cast is not converted"),
    ("pointer-reinterpret-cast", "int main(){ int x=4; auto p=reinterpret_cast<unsigned char*>(&x); return p==reinterpret_cast<unsigned char*>(&x)?0:1; }", r"unsupported\tC++ expression node 'CXXReinterpretCastExpr' is not converted"),
    ("const-cast", "int main(){ const int x=4; int *p=const_cast<int*>(&x); return *p==4?0:1; }", r"unsupported\tC++ expression node 'CXXConstCastExpr' is not converted"),
    ("enum-destination", "enum class E { k=3 }; int main(){ E e=static_cast<E>(3); return e==E::k?0:1; }", "C++ static or functional cast is not converted"),
    ("bool-source", "int main(){ bool b=true; int x=static_cast<int>(b); return x==1?0:1; }", "C++ static or functional cast is not converted"),
    ("bool-destination", "int main(){ int x=2; bool b=static_cast<bool>(x); return b?0:1; }", "C++ static or functional cast is not converted"),
    ("nonintegral-destination", "int main(){ int x=7; double y=static_cast<double>(x); return y==7.0?0:1; }", "C++ static or functional cast is not converted"),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-cast-wall-") as directory:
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
            if expected == "MATCH":
                try:
                    observed = json.loads(result.stdout)
                except (TypeError, ValueError):
                    observed = None
                if (result.returncode != 0 or not isinstance(observed, dict) or
                        observed.get("verdict") != "MATCH" or
                        observed.get("evidence", {}).get("model", {}).get("value") != "0"):
                    raise SystemExit(name + ": expected MATCH\n" + result.stdout + result.stderr)
            elif result.returncode != 3 or expected not in result.stdout + result.stderr:
                raise SystemExit(name + ": expected loud refusal\n" + result.stdout + result.stderr)
    print("C++ cast wall: 2 source-derived MATCH, 7 loud REFUSE; native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
