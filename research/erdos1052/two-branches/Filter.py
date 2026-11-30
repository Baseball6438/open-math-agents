from math import gcd
from functools import cache
from sympy import primerange
from F import test
@cache
def primes(m):
 return [int(p) for p in primerange(3,300) if pow(2,(p-1)//((p-1)&-(p-1))*m,p)==1]
def possible(d,e,P,stop,m):
 D=d*e;nodes=sum(P,[]);r=P[0][1]
 child={x:y for path in P for x,y in zip(path,path[1:])};child.update({x:0 for x in stop})
 for p in primes(m):
  if D%p:continue
  n=D;x=1
  while n%p==0:n//=p;x*=p
  if x>2**89:continue
  prev=0
  while x>1:
   if x in (d,e):
    if prev:break
    return False
   if x in nodes:
    if prev and child.get(x,prev)!=prev:return False
    break
   if x%3!=1 or not test(x):return False
   prev=x;x+=1;x//=x&-x
 return True
