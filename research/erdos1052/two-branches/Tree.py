from math import gcd,prod
from sympy import factorint,isprime
from functools import cache
from F import test
paths={
 '19':[[3,5,19,607],[7,223],[31,3967]],
 '79':[[3,5,79,157],[7,223,1783],[31,61,121,967,1933],[127]],
 '61':[[3,11,43],[7,13,25],[31,61]],
 '991':[[3,11,43],[7,13,25,199,397],[31,991],[127]]}
@cache
def nodes(E,k):
 m=2**(k+1);z=[]
 def walk(b,step,old):
  if b<=128:qs=factorint(2**b+1)
  else:qs=range(1+step*(1 if step%3==1 else 2),E+1,3*step)
  for q in qs:
   if q>E or q%step!=1 or q%3!=2:continue
   if old and pow(2,old,q)==q-1:continue
   if pow(2,b,q)!=q-1 or not isprime(q):continue
   v=1
   while pow(2,b,q**(v+1))==q**(v+1)-1:v+=1
   if v%2:z.append((q,v));walk(b*q,m*q,b)
 walk(2**k,m,0);return tuple(z)
def states(tag,E,q,v,*,inert=True):
 P=paths[tag];V=sum(P,[]);I=prod(x for p in P for x in p[:-1]);M=prod(V);N=prod(x+1 for x in V);child={x:y for p in P for x,y in zip(p,p[1:])}
 # An inert terminal needs an odd register valuation. A split terminal allows any valuation.
 t=1 if inert else 0
 while q**((t+1)//2)<=E:
  x=q**(t+v);trace=[];u=N;w=M
  while x>1:
   if trace and 13<=x<=E and gcd(x,I)==1 and x not in V:
    a=0;h=x
    while h%q==0:a+=1;h//=q
    if a<=t and q**(t-a)<=E:yield (x,t-a,list(reversed(trace)))
   if x in V:
    if not trace or child.get(x,trace[-1])==trace[-1]:yield ('free',t,list(reversed(trace))+[x])
    break
   if x%3!=1 or gcd(x,w)>1 or not test(x):break
   u*=x+1;w*=x
   if u>=2*w:break
   trace.append(x);x+=1;x//=x&-x
  else:yield ('free',t,list(reversed(trace)))
  t+=2 if inert else 1
if __name__=='__main__':
 import sys
 E=2**int(sys.argv[1]);G=[]
 for k in range(2,E.bit_length()):G+=list(nodes(E,k))
 print('nodes',G,flush=True)
 for tag in paths:
  z=[(q,v,h,t,p) for q,v in set(G) for h,t,p in states(tag,E,q,v)]
  print(tag,len(z),'free',[(q,v,h,t) for q,v,h,t,p in z if h=='free'][:20],'first',[(q,h,t) for q,v,h,t,p in z[:12]],flush=True)
