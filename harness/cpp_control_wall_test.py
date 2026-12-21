#!/usr/bin/env python3
"""Source-derived C++23 control-flow wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
EXTRACT=ROOT/'extractors/c/extract.py'; RUNNER=ROOT/'.lake/build/bin/c-torture-run'
CASES=[
 ('if-else','int main(){ int x=2; if(x==2) return 0; else return 1; }',0),
 ('while-loop','int main(){ int i=0; while(i<3) ++i; return i==3?0:1; }',0),
 ('for-loop','int main(){ int s=0; for(int i=0;i<3;++i) s+=i; return s==3?0:1; }',0),
 ('switch-case','int main(){ int x=2; switch(x){case 1:return 1; case 2:return 0; default:return 1;} }',0),
]
def run(c,t=180): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 if not RUNNER.exists(): raise SystemExit('build c-torture-run first')
 matches=[]
 hung=[]
 with tempfile.TemporaryDirectory(prefix='cpp-control-wall-') as d:
  w=Path(d)
  for i,(name,src,expected) in enumerate(CASES):
   p=w/f'{i}.cpp'; p.write_text(src); native_hung=False
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{i}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    try:
     c=run(flags+[str(p),'-o',str(b)])
    except subprocess.TimeoutExpired:
     native_hung=True
     break
    if c.returncode: raise SystemExit(name+': compile failed\n'+c.stderr)
    try:
     native = run([str(b)],30)
    except subprocess.TimeoutExpired:
     native_hung=True
     break
    if native.returncode != expected: raise SystemExit(name+': native disagreement')
   if native_hung:
    hung.append(name)
    continue
   e=w/f'{i}.json'; x=run(['python3',str(EXTRACT),'--lang','c++','-o',str(e),str(p)])
   if x.returncode: raise SystemExit(name+': extraction failed\n'+x.stderr)
   m=run([str(RUNNER),'--single',str(e),'4096'])
   if m.returncode != 0 or f'ok\t{expected}' not in m.stdout:
    raise SystemExit(name+': model result changed\n'+m.stdout+m.stderr)
   matches.append(name)
 print('C++ control-flow wall: %d MATCH rows, %d HUNG rows' % (len(matches),len(hung)))
 if hung: print('no oracle result is claimed for HUNG rows: '+', '.join(hung))
if __name__=='__main__': raise SystemExit(main())
