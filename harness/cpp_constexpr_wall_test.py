#!/usr/bin/env python3
"""Source-derived C++23 constexpr and type-trait wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
EXTRACT=ROOT/'extractors/c/extract.py'; RUNNER=ROOT/'.lake/build/bin/c-torture-run'
CASES=[
 ('constexpr-local','int main(){ constexpr int k=7; return k==7?0:1;}','MATCH'),
 ('constexpr-function','constexpr int f(int x){return x+1;} int main(){return f(2)==3?0:1;}','REFUSE'),
 ('typedef-sizeof','#include <cstdint>\nusing U=uint32_t; int main(){return sizeof(U)==4?0:1;}','REFUSE'),
 ('static-constexpr-member','#include <cstdint>\nstruct C{static constexpr uint32_t k=7;}; int main(){return C::k==7?0:1;}','EXTRACT'),
]
def run(c,t=180): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 if not RUNNER.exists(): raise SystemExit('build c-torture-run first')
 with tempfile.TemporaryDirectory(prefix='cpp-constexpr-wall-') as d:
  w=Path(d)
  for i,(name,src,expected) in enumerate(CASES):
   p=w/f'{i}.cpp'; p.write_text(src); native=[]
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{i}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    c=run(flags+[str(p),'-o',str(b)]); 
    if c.returncode: raise SystemExit(name+': compile failed\n'+c.stderr)
    native.append(run([str(b)],30))
   if any(x.returncode != 0 for x in native): raise SystemExit(name+': native disagreement')
   e=w/f'{i}.json'; x=run(['python3',str(EXTRACT),'--lang','c++','-o',str(e),str(p)])
   if x.returncode:
    if expected=='EXTRACT':
     continue
    raise SystemExit(name+': extraction failed\n'+x.stderr)
   m=run([str(RUNNER),'--single',str(e),'4096'])
   if expected=='MATCH' and not (m.returncode==0 and m.stdout.startswith('ok\t')): raise SystemExit(name+': expected MATCH\n'+m.stdout+m.stderr)
   if expected=='REFUSE' and 'unsupported\t' not in m.stdout+m.stderr: raise SystemExit(name+': expected loud refusal\n'+m.stdout+m.stderr)
   if expected=='EXTRACT' and m.returncode not in (2,3): raise SystemExit(name+': expected extraction boundary\n'+m.stdout+m.stderr)
 print('C++ constexpr/type-trait wall: 1 MATCH, 2 loud REFUSE, 1 EXTRACT; native O0/O2/ASan+UBSan agree')
if __name__=='__main__': raise SystemExit(main())
