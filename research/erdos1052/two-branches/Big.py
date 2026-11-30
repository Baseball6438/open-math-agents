from Target import *
from functools import cache
from pathlib import Path
import ast,subprocess,sys
from sympy import isprime
@cache
def certify(n):
 if n==2:return
 f=fac(n-1);assert prod(p**a for p,a in f.items())==n-1
 for p in f:
  certify(p)
  for g in range(2,2000):
   if pow(g,n-1,n)==1 and gcd(pow(g,(n-1)//p,n)-1,n)==1:break
  else:raise AssertionError(n)
def build(k,L):
 m=2**(k+1);seen=[]
 def walk(b,step,old):
  if step>=L:return
  if b<=128:
   fs=fac(2**b+1);assert prod(p**a for p,a in fs.items())==2**b+1
   for p in fs:certify(p)
   qs=fs
  else:
   qs=map(int,subprocess.check_output(['./ordered',str(step),str(L),bin(b)[2:]],text=True).split())
  for q in qs:
   if q>L or q%3!=2 or q%step!=1 or not isprime(q):continue
   if old and pow(2,old,q)==q-1:continue
   if pow(2,b,q)!=q-1:continue
   v=1
   while pow(2,b,q**(v+1))==q**(v+1)-1:v+=1
   if v%2:seen.append((q,v));walk(b*q,m*q,b)
 walk(2**k,m,0);return seen
def verify(tag,d,b,k,mult,lim,G):
 P=paths[tag];E=2**b+1;T=prep(P);V,I,ch,M,N=T;surv=[]
 def cand(e):
  if e<=2**32 or e<d or e>E or e%2==0 or e%mult or e%3 in (0,d%3) or gcd(e,I)>1 or e in V:return
  D=d*e
  if any(D%x**2==0 for x in V):return
  i=check(P,[p[-1] for p in P if gcd(p[-1],D)==1]+[d,e],D,202)
  assert i,(tag,d,e)
 for q,v in G:
  if q>lim:continue
  t=0
  while q**t<=E:
   a=v+vp(d,q)+t
   if a%2==0:
    st,ok=tracing(q**a,d,T)
    for y in st:
     if vp(y,q)==t:cand(y)
    if ok:
     stride=mult*q**max(0,t-vp(mult,q))
     if E//stride>100000:surv.append((q,v,t))
     else:
      for e in range(stride,E+1,2*stride):
       if vp(e,q)==t:cand(e)
   t+=1
 return surv
if __name__=='__main__':
 k=int(sys.argv[1]);rows=[]
 for tag in ('79','991'):
  for s in open('T'+tag):
   d,b,options=s.split(' ',2)
   rows += [(tag,int(d),int(b),m,L) for j,m,L in ast.literal_eval(options) if j==k]
 if rows:
  G=build(k,max(r[-1] for r in rows));print(k,'nodes',G,flush=True)
  for tag,d,b,m,L in rows:
   left=verify(tag,d,b,k,m,L,G)
   if left:print('left',tag,d,b,k,left,flush=True)
  print('checked',len(rows),flush=True)
