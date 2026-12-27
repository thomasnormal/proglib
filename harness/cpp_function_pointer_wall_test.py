#!/usr/bin/env python3
"""Source-derived C++23 function-pointer rows for the front door."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
 ("free-function-pointer-call", "int f(int x){return x+1;} int main(){int (*p)(int)=f; return p(2)==3?0:1;}", 0),
 ("address-function-pointer-call", "int f(int x){return x+1;} int main(){auto p=&f; return (*p)(2)==3?0:1;}", 3),
 ("static-integral-cast-function-pointer-call", "int f(int x){return x+1;} int main(){int (*p)(int)=f; return p(static_cast<int>(2))==3?0:1;}", 0),
 ("static-member-function-pointer-call", "struct C{static int f(int x){return x+1;}}; int main(){auto p=&C::f; return (*p)(2)==3?0:1;}", 3),
 ("null-function-pointer-compare", "int main(){int (*p)(int)=nullptr; return p==nullptr?0:1;}", 0),
 ("nested-pointer-integer-cast", "int f(int x){return x+1;} int main(){int (*p)(int)=f; return p((int)(long)(void*)0)==1?0:1;}", 3),
]
def run(cmd, timeout=90):
 return subprocess.run(cmd,cwd=str(ROOT),text=True,capture_output=True,timeout=timeout,check=False)
def main():
 clang=os.environ.get("LEAN_C_CLANGXX","clang++")
 matches=refusals=0
 with tempfile.TemporaryDirectory(prefix="cpp-fnptr-wall-") as td:
  work=Path(td)
  for i,(name,src,expected) in enumerate(CASES):
   path=work/f"{i}.cpp"; path.write_text(src)
   native=[]
   for opt,suf in (("-O0","o0"),("-O2","o2"),("-O0","san")):
    binary=work/f"{i}.{suf}"; flags=[clang,"--no-default-config","-std=c++23",opt,"-fno-strict-aliasing"]
    if suf=="san": flags += ["-fsanitize=undefined,address","-fno-sanitize-recover=all"]
    c=run(flags+[str(path),"-o",str(binary)])
    if c.returncode: raise SystemExit(name+": native compile failed\n"+c.stderr)
    native.append(run([str(binary)],timeout=30))
   result=run([str(LEANC),"--lang","c++",str(path),"--cache",str(work/"cache"),"--fuel","4096","--compare","--json"])
   if result.returncode != 0 and "approved parser plugin is required" in result.stdout + result.stderr:
    print("C++ function-pointer wall: no oracle result claimed (parser plugin setup missing)")
    return 77
   if any(x.returncode != 0 for x in native): raise SystemExit(name+": native disagreement")
   if result.returncode != expected: raise SystemExit(name+": unexpected result\n"+result.stdout+result.stderr)
   if expected == 3 and '"verdict": "REFUSE"' not in result.stdout+result.stderr:
    raise SystemExit(name+": missing front-door refusal\n"+result.stdout+result.stderr)
   refusals += expected == 3; matches += expected == 0
 print(f"C++ function-pointer wall: {matches} MATCH, {refusals} loud REFUSE; native O0/O2/ASan+UBSan agree")
 return 0
if __name__ == "__main__": raise SystemExit(main())
