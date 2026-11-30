from Tree import paths
from F import check,test
from functools import cache
from math import prod,gcd
from fractions import Fraction as R
from sympy import factorint,n_order
from itertools import product
@cache
def fac(n):return factorint(n)
@cache
def order(p):
 m=int(n_order(2,p));return (m&-m).bit_length()-2
def vp(x,p):
 t=0
 while x%p==0:x//=p;t+=1
 return t
def prep(P):
 V=sum(P,[]);return V,prod(x for path in P for x in path[:-1]),{x:y for path in P for x,y in zip(path,path[1:])},prod(V),prod(x+1 for x in V)
def tracing(x,d,T):
 V,I,ch,M,N=T;used=M;num=N;child=0;st=[]
 while x>1:
  if child:st.append(x)
  if x==d:return st,bool(child)
  if x in V:return st,not child or ch.get(x,child)==child
  if x%3!=1 or gcd(x,used)>1 or not test(x):break
  num*=x+1;used*=x
  if num>=2*used:break
  child=x;x+=1;x//=x&-x
 else:return st,True
 return st,False
def pref(tag,d,b):
 P=paths[tag];T=prep(P);V,I,ch,M,N=T;E=2**b+1;bottom=2**32
 if E<=bottom:return []
 def cand(e):
  if e<=bottom or e<d or e>E or gcd(e,I)>1 or e in V or e%3 in (0,d%3):return
  D=d*e
  if any(D%x**2==0 for x in V):return
  z=check(P,[p[-1] for p in P if gcd(p[-1],D)==1]+[d,e],D,202)
  assert z,(tag,d,e)
 def options(p,seed,k):
  v=fac(d)[p];acc=[];es=set();extra=0
  if seed:
   if p%3!=2 or max(fac(d))>=(2**(k+1))*p+1:return 1,None
   m=int(n_order(2,p));extra=vp(pow(2,m//2)+1,p) if p<1000 else None
   if extra is None:
    if pow(2,m//2,p*p)==p*p-1:return 1,None
    extra=1
   u=1
   while 2**(k+1)*p**u+1<=E:u+=1
   extra+=u-1
  t=0
  while p**t<=E:
   for w in range(extra+1):
    B=v+t+w
    if p%3==2 and p not in V and B%2:continue
    st,ok=tracing(p**B,d,T)
    if ok:acc.append(t)
    es.update(y for y in st if bottom<y<=E and vp(y,p)==t)
   t+=1
  for e in es:cand(e)
  # After testing all possible stops at e, a surviving e must have one of acc valuations.
  return (p**min(acc),acc) if acc else (0,[])
 if gcd(d,I)>1 or d in V:return []
 ps=list(fac(d));plain={p:options(p,False,None)[0] for p in ps}
 out=[]
 for k in range(2,E.bit_length()):
  mult=1
  for p in ps:
   g=plain[p] if order(p)!=k else options(p,True,k)[0]
   mult*=g
   if not mult:break
  if mult==0:continue
  if E//mult<200:
   for e in range(mult,E+1,2*mult):cand(e)
   continue
  lim=max(d,E//mult)
  if 2**(k+1)>=lim:continue
  out.append((k,mult,lim))
 return out
if __name__=='__main__':
 import sys,glob
 tag=sys.argv[1]
 for f in sorted(glob.glob('G'+tag+'-*')):
  for line in open(f):
   d,b=map(int,line.split());assert b
   if b<32:continue
   rows=pref(tag,d,b)
   if rows:print(d,b,rows,flush=True)
