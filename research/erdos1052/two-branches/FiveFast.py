from sympy import isprime
from Big import verify,certify
from Target import *
from Pair import prepare
from Tree import states
from Filter import possible
from pathlib import Path
import subprocess
def ladder(L):
 seen=[]
 def walk(b,step,old):
  if step>=L:return
  if b<=128:
   f=fac(2**b+1);assert prod(p**a for p,a in f.items())==2**b+1
   for p in f:certify(p)
   qs=f
  else:qs=map(int,subprocess.check_output(['./ordered',str(step),str(L),bin(b)[2:]],text=True).split())
  for q in qs:
   if q>L or q%step!=1 or q%3!=2 or not isprime(q):continue
   if pow(2,old,q)==q-1 or pow(2,b,q)!=q-1:continue
   v=1
   while pow(2,b,q**(v+1))==q**(v+1)-1:v+=1
   if v%2:seen.append((q,v));walk(b*q,4*q,b)
 # If 5|a, 2^10+1=25*41 divides S. If 41 divides a/10, then
 # 2^82+1 divides S; choose its explicit inert odd-valuation prime.
 assert 2**10+1==25*41
 q=43249589
 assert q%3==2 and isprime(q) and vp(2**82+1,q)==1
 if 41<=L:seen.append((41,1))
 if q<=L:seen.append((q,1));walk(82*q,4*q,82)
 return seen
def small(E):
 G=ladder(E);num=hcount=0
 for q,v in G:
  for h,t,path in states('61',E,q,v):
   assert h!='free'
   if h%5==0:continue
   P,en,b=prepare('61',q,v,h,t,path);assert b
   b=next(i for i in range(2,90) if check(P,[x for x in en(h) if x!=25],h,i));Y=min(E,2**b+1);T=prep(P);V,I,ch,M,N=T;step=q**t
   for p,z in fac(h).items():
    if order(p)==1:continue
    x=p**z
    if x==h or (x not in V and (x%3!=1 or gcd(x,M)>1 or N*(x+1)>=2*M*x)):
     if step%p:step*=p
   hcount+=1
   # Ord_29(2)=28. Either the missing 841 forces 29^2|y,
   # or 7|a and an inert terminal from 2^14+1 divides y.
   divisors=[1]
   if h==841:
    assert int(n_order(2,29))==28 and (2**14+1)==5*29*113
    divisors=[841,113]
    def lift(exp,st,old):
     for p in range(1+st,Y//41+1,st):
      if p%3!=2 or not isprime(p) or pow(2,exp,p)!=p-1 or pow(2,old,p)==p-1:continue
      if vp(pow(2,exp)+1,p)%2:
       divisors.append(p);lift(exp*p,4*p,exp)
    lift(14*113,4*113,14)
   for y in range(step,Y+1,2*step):
    if all(y%c for c in divisors):continue
    if y<17 or y%5==0 or vp(y,q)!=t or y%3 in (0,h%3) or y in V:continue
    D=h*y
    if gcd(D,I)>1 or any(D%x**2==0 for x in V):continue
    if not possible(h,y,P,{25,path[-1]},2):continue
    good=True
    for p,val in fac(y).items():
     o=int(n_order(2,p))
     if (o&-o)==4 and o%3!=0 and o%25!=0:continue
     saves,ok=tracing(p**(val+vp(h,p)),h,T)
     if not ok and y not in saves:good=False;break
    if not good:continue
    i=check(P,[x for x in en(D) if x!=25]+[y],D,202);assert i,(h,y)
    num+=1
 print('small',G,hcount,num,flush=True)
if __name__=='__main__':
 small(2**32)
 import ast
 rows=[(int(d),int(b),m,L) for s in open('T5') for d,b,r in [s.split(' ',2)] for k,m,L in ast.literal_eval(r)]
 G=ladder(max(L for d,b,m,L in rows));print('nodes',G,flush=True)
 for d,b,m,L in rows:
  left=verify('61',d,b,1,m,L,G)
  if left:print('left',d,b,left,flush=True)
 print('checked',len(rows),flush=True)
