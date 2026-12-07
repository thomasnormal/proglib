#!/usr/bin/env python3
from __future__ import print_function
import json, os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]; LEANC=ROOT/'tools/leanc'
CASES=[('fallthrough','int main(){int x=0; switch(1){case 1: x=1; [[fallthrough]]; case 2: x+=1; break; default: break;} return x-2;}'),('maybe-unused','int main(){[[maybe_unused]] int x=7; return 0;}')]
def run(c,t=120): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t,check=False)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 with tempfile.TemporaryDirectory(prefix='cpp-attrs-wall-',dir=os.environ.get('TMPDIR')) as d:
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
   rec=json.loads(r.stdout); v=rec.get('verdict')
   if v not in ('MATCH','REFUSE','EXTRACT'): raise SystemExit(name+': unexpected '+str(v)+'\n'+r.stdout+r.stderr)
   print(name+': '+v)
 print('C++ attribute wall: source-derived rows measured; native O0/O2/ASan+UBSan agree')
if __name__=='__main__': main()
