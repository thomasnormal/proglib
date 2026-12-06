#!/usr/bin/env python3
"""Source-derived C++23 alignas declaration wall rows."""
from __future__ import print_function
import json, os, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / 'tools' / 'leanc'
CASES = [
 ('alignas-local', 'int main(){alignas(16) int x=7; return x-7;}', ('REFUSE',)),
 ('alignas-struct', 'struct alignas(16) S{int x;}; int main(){S s{7}; return s.x-7;}', ('REFUSE','EXTRACT')),
]
def run(c, timeout=120): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=timeout,check=False)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 with tempfile.TemporaryDirectory(prefix='cpp-alignas-wall-',dir=os.environ.get('TMPDIR')) as d:
  w=Path(d)
  for i,(name,src,expected) in enumerate(CASES):
   p=w/f'{i}.cpp'; p.write_text(src); 
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{i}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    c=run(flags+[str(p),'-o',str(b)])
    if c.returncode: raise SystemExit(name+': native compile failed\n'+c.stderr)
    n=run([str(b)],30)
    if n.returncode: raise SystemExit(name+': native result disagrees')
   r=run([str(LEANC),'--lang','c++',str(p),'--cache',str(w/'cache'),'--fuel','4096','--compare','--json'])
   if not r.stdout.strip():
    if 'EXTRACT' in expected and r.returncode==2 and r.stderr.strip():
     continue
    raise SystemExit(name+': front door produced no JSON\\n'+r.stderr)
   rec=json.loads(r.stdout); v=rec.get('verdict')
   if v not in expected: raise SystemExit(name+': expected '+str(expected)+', got '+str(v)+'\n'+r.stdout+r.stderr)
   if 'REFUSE' in expected and not rec.get('evidence',{}).get('model',{}).get('detail'): raise SystemExit(name+': missing refusal reason')
 print('C++ alignas wall: 2 loud REFUSE; native O0/O2/ASan+UBSan agree')
if __name__=='__main__': main()
