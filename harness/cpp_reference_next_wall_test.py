#!/usr/bin/env python3
"""Source-derived C++23 reference aliasing wall rows."""
from __future__ import print_function
import os
from pathlib import Path
import subprocess
import tempfile
ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "extractors" / "c" / "extract.py"
RUNNER = ROOT / ".lake" / "build" / "bin" / "c-torture-run"
CASES = [
 ("reference-parameter", "int inc(int &x){ return ++x; } int main(){ int x=2; return inc(x)==3 ? 0 : 1; }", "REFUSE"),
 ("reference-local", "int main(){ int x=2; int &r=x; r++; return x==3 ? 0 : 1; }", "MATCH"),
 ("reference-return", "int &pick(int &x){ return x; } int main(){ int x=2; pick(x)=3; return x==3 ? 0 : 1; }", "REFUSE"),
 ("reference-global-return", "int g=2; int &pick(){ return g; } int main(){ return g==2 ? 0 : 1; }", "REFUSE"),
]
def run(cmd, timeout=180, env=None):
 return subprocess.run(cmd, cwd=str(ROOT), text=True, capture_output=True, timeout=timeout, env=env)
def main():
 clang=os.environ.get("LEAN_C_CLANGXX","clang++")
 if not RUNNER.exists(): raise SystemExit("build c-torture-run before measuring references")
 with tempfile.TemporaryDirectory(prefix="cpp-reference-next-wall-") as d:
  work=Path(d)
  for i,(name,source,expected) in enumerate(CASES):
   path=work/(str(i)+".cpp"); path.write_text(source)
   native=[]
   for opt,suf in (("-O0","o0"),("-O2","o2"),("-O0","san")):
    binary=work/(str(i)+"."+suf); flags=[clang,"--no-default-config","-std=c++23",opt,"-fno-strict-aliasing"]
    if suf=="san": flags += ["-fsanitize=undefined,address","-fno-sanitize-recover=all"]
    built=run(flags+[str(path),"-o",str(binary)])
    if built.returncode: raise SystemExit(name+": native compile failed\n"+built.stderr)
    native.append(run([str(binary)],timeout=30))
   envelope=work/(str(i)+".json"); extracted=run(["python3",str(EXTRACT),"--lang","c++","-o",str(envelope),str(path)])
   if extracted.returncode: raise SystemExit(name+": extraction failed\n"+extracted.stderr)
   model=run([str(RUNNER),"--single",str(envelope),"4096"])
   model_text=model.stdout+model.stderr
   if expected == "MATCH":
    if "ok\t0" not in model_text: raise SystemExit(name+": expected model MATCH value 0\n"+model_text)
   elif "unsupported\t" not in model_text: raise SystemExit(name+": expected loud REFUSE\n"+model_text)
   if native[0].returncode != native[1].returncode or native[2].returncode != 0: raise SystemExit(name+": native O0/O2/ASan+UBSan disagreement")
 print("C++ reference-next wall: local MATCH, parameter/return/global-return REFUSE; native O0/O2/ASan+UBSan agree")
if __name__ == "__main__": raise SystemExit(main())
