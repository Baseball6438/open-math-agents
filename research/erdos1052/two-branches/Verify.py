"""Replay the two branch exclusions. Requires Python, SymPy, and a C++17 compiler."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys,shutil,ast,os
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as R
from collections import Counter
from Tree import paths,nodes
from F import check
from Big import build
from Sieve import run
from contextlib import redirect_stdout
from io import StringIO
root=Path(__file__).resolve().parent
def output(args):return subprocess.check_output(args,text=True)
def save(name,text):Path(name).write_text(text)
def go():
 assert __debug__
 for k in range(2,33):assert set(nodes(2**32,k))==set(build(k,2**32))
 capture=StringIO()
 with redirect_stdout(capture):run(2**32)
 assert capture.getvalue().splitlines()==['19 5 2 32','79 5 0 0','61 8 2 28','991 5 0 0']
 print('Small registers checked.',flush=True)
 def stage(tag):
  B=21 if tag=='991' else 22;P=paths[tag];u=2**(B+1)+4
  assert check(P,[p[-1] for p in P],1,B)>0
  assert 2*R(u,u-1)**2/(1+R(1,2**B))<2/(1+R(1,2**202))
  save('i'+tag,output([sys.executable,'Input.py',tag,str(B)]))
  s=output(['./event','i'+tag,'13','10000000']);save('full'+tag,s)
  ds=list(map(int,s.splitlines()));assert len(ds)=={'79':7148,'991':897,'61':2991}[tag]
  for i in range(3):
   g=output([sys.executable,'Gaps.py',tag,str(i)])
   z=[list(map(int,line.split())) for line in g.splitlines()]
   assert [d for d,b in z]==ds[i::3] and all(2*b+1<202 and b>0 for d,b in z)
   save('G'+tag+'-'+str(i),g)
  t=output([sys.executable,'Target.py',tag]);save('T'+tag,t)
  assert len(t.splitlines())=={'79':116,'991':13,'61':55}[tag]
  print(tag,'all smaller registers covered.',flush=True)
 with ThreadPoolExecutor(3) as pool:list(pool.map(stage,['79','991','61']))
 hist=Counter()
 for tag in ('79','991'):
  for l in open('T'+tag):
   for k,m,h in ast.literal_eval(l.split(' ',2)[2]):hist[k]+=1
 assert dict(hist)=={2:54,3:37,4:21,5:9,6:3,7:3,8:1,10:1}
 for k,n in sorted(hist.items()):
  out=output([sys.executable,'Big.py',str(k)]).splitlines()
  assert len(out)==2 and out[-1]=='checked '+str(n),out
 print('Both configurations excluded.',flush=True)
 hist61=Counter(k for line in open('T61') for k,_,_ in ast.literal_eval(line.split(' ',2)[2]))
 assert sum(hist61.values())==104
 for k,n in sorted(hist61.items()):
  out=output([sys.executable,'B61.py',str(k)]).splitlines()
  assert len(out)==2 and out[-1]=='checked '+str(n),out
 rows5=output([sys.executable,'Target5.py','61']);save('T5',rows5)
 assert len(rows5.splitlines())==226
 final=output([sys.executable,'FiveFast.py']).splitlines()
 assert final==['small [(41, 1), (43249589, 1)] 2 316','nodes [(41, 1), (43249589, 1), (1399556700041, 1)]','checked 226'],final
 print('The exponent restrictions for the 61 branch also passed.',flush=True)
if __name__=='__main__':
 with TemporaryDirectory() as temp:
  for f in root.glob('*.py'):shutil.copy(f,temp)
  for f in ('event','ordered'):
   subprocess.run(['g++','-std=c++17','-O3',str(root/(f+'.cpp')),'-o',str(Path(temp)/f)],check=True)
  os.chdir(temp);go()
