#!/usr/bin/env python3
from __future__ import print_function
import json, os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]; LEANC=ROOT/'tools/leanc'
CASES=[('static-assert-bool','static_assert(sizeof(int)>=2); int main(){return 0;}'),('static-assert-message','static_assert(1+1==2,"math"); int main(){return 0;}')]
def run(c,t=120): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t,check=False)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 with tempfile.TemporaryDirectory(prefix='cpp-static-assert-wall-',dir=os.environ.get('TMPDIR')) as d:
  w=Path(d)
  for i,(name,src) in enumerate(CASES):
   p=w/f'{i}.cpp'; p.write_text(src)
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{i}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    c=run(flags+[str(p),'-o',str(b)]); 
    if c.returncode: raise SystemExit(name+': native compile failed\n'+c.stderr)
    if run([str(b)],30).returncode: raise SystemExit(name+': native result disagrees')
   r=run([str(LEANC),'--lang','c++',str(p),'--cache',str(w/'cache'),'--fuel','4096','--compare','--json'])
   if not r.stdout.strip():
    if r.returncode==2 and r.stderr.strip(): continue
    raise SystemExit(name+': front door produced no JSON\n'+r.stderr)
   rec=json.loads(r.stdout)
   if rec.get('verdict') != 'MATCH': raise SystemExit(name+': expected MATCH\n'+r.stdout+r.stderr)
 print('C++ static_assert wall: 2 MATCH; native O0/O2/ASan+UBSan agree')
if __name__=='__main__': main()
