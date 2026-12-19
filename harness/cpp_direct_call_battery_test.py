#!/usr/bin/env python3
"""Differential battery for the conservative C++ scalar direct-call slice."""

from __future__ import print_function

import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"

MATCH_CASES = [
    ("identity", "int f(int x){return x;} int main(){return f(7)-7;}", 0),
    ("add", "int f(int x,int y){return x+y;} int main(){return f(2,3)-5;}", 0),
    ("subtract", "int f(int x,int y){return x-y;} int main(){return f(7,3)-4;}", 0),
    ("multiply", "int f(int x,int y){return x*y;} int main(){return f(3,4)-12;}", 0),
    ("conditional", "int f(int x){return x<0?-x:x;} int main(){return f(-9)-9;}", 0),
    ("nested", "int g(int x){return x+1;} int f(int x){return g(x)*2;} int main(){return f(4)-10;}", 0),
    ("unsigned", "unsigned f(unsigned x){return x+3;} int main(){return f(4u)-7;}", 0),
    ("zero_arg", "int f(){return 9;} int main(){return f()-9;}", 0),
    ("static_function", "static int f(int x){return x+2;} int main(){return f(5)-7;}", 0),
    ("inline_function", "inline int f(int x){return x+2;} int main(){return f(5)-7;}", 0),
    ("constexpr_function", "constexpr int f(int x){return x+2;} int main(){return f(5)-7;}", 0),
    ("const_param", "int f(const int x){return x+2;} int main(){return f(5)-7;}", 0),
    ("local_argument", "int f(int x){return x+2;} int main(){int x=5; return f(x)-7;}", 0),
    ("expression_argument", "int f(int x){return x+2;} int main(){return f(2+3)-7;}", 0),
    ("call_in_branch", "int f(int x){return x+2;} int main(){if (f(5)!=7) return 1; return 0;}", 0),
    ("call_in_loop", "int f(int x){return x+1;} int main(){int s=0; for(int i=0;i<3;i++) s+=f(i); return s-6;}", 0),
    ("call_result_compare", "int f(int x){return x*2;} int main(){return f(4)==8?0:1;}", 0),
    ("call_result_conditional", "int f(int x){return x;} int main(){return f(1)?0:1;}", 0),
    ("negative_result", "int f(int x){return -x;} int main(){return f(3)+3;}", 0),
    ("compound_body", "int f(int x){int y=x; y+=2; return y;} int main(){return f(5)-7;}", 0),
    ("two_calls", "int f(int x){return x+1;} int main(){return f(2)+f(3)-7;}", 0),
    ("call_chain", "int g(int x){return x+1;} int f(int x){return g(x)+1;} int main(){return f(5)-7;}", 0),
    ("unsigned_compare", "unsigned f(unsigned x){return x+1u;} int main(){return f(4u)==5u?0:1;}", 0),
    ("bool_branch", "int f(int x){return x>0;} int main(){return f(1)?0:1;}", 0),
    ("short_circuit", "int f(int x){return x;} int main(){return f(1)&&f(2)?0:1;}", 0),
    ("call_after_update", "int f(int x){return x+1;} int main(){int x=4; x++; return f(x)-6;}", 0),
    ("call_argument_update", "int f(int x){return x;} int main(){int x=4; return f(++x)-5;}", 0),
    ("call_modulo", "int f(int x,int y){return x%y;} int main(){return f(17,5)-2;}", 0),
    ("call_constexpr_math", "constexpr int f(int x){return x*x+1;} int main(){return f(3)-10;}", 0),
    ("call_return_unsigned", "unsigned f(unsigned x){return x-1u;} int main(){return f(4u)-3;}", 0),
]

OVERLOAD_CASES = [
    ("overload_int_long", "int f(int x){return 1;} long f(long x){return 2;} int main(){return f(3)==1?0:1;}"),
    ("overload_signed_unsigned", "int f(int x){return 1;} int f(unsigned x){return 2;} int main(){return f(3)==1?0:1;}"),
    ("overload_double", "int f(int x){return 1;} double f(double x){return 2;} int main(){return f(3)==1?0:1;}"),
    ("overload_zero", "int f(){return 1;} int f(int){return 2;} int main(){return f()==1?0:1;}"),
    ("overload_static", "static int f(int x){return x;} int f(long x){return x+1;} int main(){return f(3)-3;}"),
    ("overload_two_args", "int f(int,int){return 1;} int f(long,long){return 2;} int main(){return f(1,2)==1?0:1;}"),
    ("overload_bool_int", "int f(int x){return 1;} int f(bool x){return 2;} int main(){return f(1)==1?0:1;}"),
    ("overload_char_int", "int f(int x){return 1;} int f(char x){return 2;} int main(){return f(1)==1?0:1;}"),
    ("overload_unsigned_long", "int f(unsigned x){return 1;} int f(unsigned long x){return 2;} int main(){return f(1u)==1?0:1;}"),
    ("overload_inline", "inline int f(int x){return x;} int f(long x){return x+1;} int main(){return f(2)-2;}"),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=ROOT, text=True, capture_output=True,
                          timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-direct-call-battery-") as directory:
        work = Path(directory)
        for index, (name, source, expected) in enumerate(MATCH_CASES):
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
                if native.returncode != expected:
                    raise SystemExit(name + ": native result changed")
            result = run([str(LEANC), "--lang", "c++", "--compare", "--fuel", "4096",
                          "--cache", str(work / "cache"), "--json", str(path)])
            if result.returncode != 0:
                raise SystemExit(name + ": expected MATCH\n" + result.stdout + result.stderr)
            if json.loads(result.stdout).get("verdict") != "MATCH":
                raise SystemExit(name + ": model/native verdict changed")
        for index, (name, source) in enumerate(OVERLOAD_CASES, start=len(MATCH_CASES)):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            native = run([clang, "--no-default-config", "-std=c++23", "-O0",
                          "-fno-strict-aliasing", "-fsyntax-only", str(path)])
            if native.returncode:
                raise SystemExit(name + ": native syntax check failed\n" + native.stderr)
            result = run([str(LEANC), "--lang", "c++", "--compare", "--fuel", "4096",
                          "--cache", str(work / "cache"), "--json", str(path)])
            if result.returncode != 3 or "C++ direct call has no C++ call rule" not in result.stdout:
                raise SystemExit(name + ": expected loud overload refusal\n" + result.stdout + result.stderr)
    print("C++ direct-call battery: 30 MATCH scalar calls, 10 loud overload REFUSE rows, native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
