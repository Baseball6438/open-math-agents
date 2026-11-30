from functools import lru_cache
from math import prod,gcd
@lru_cache(None)
def test(q):
 if q<=1 or pow(2,q*(q-1),q)!=1:return False
 for p in (3,5,7,11,13,17,19,23,29,31,47,73,89,127,223,233):
  if q%p==0:
   while q%p==0:q//=p
   return q==1
 return True
def scan(paths,openings,D,A,cap=85):
 nodes=sum(paths,[]);M=prod(nodes);N=prod(x+1 for x in nodes)
 ends=tuple(openings);G=prod(ends)
 states=[(ends,M)]
 for L in range(1,cap+1):
  t=2**L;ns=[]
  for regs,used in states:
   def rec(i,v,c):
    if i<len(regs):
     old=regs[i];q=old*2-1;rec(i+1,v+(q+1,),c)
     if q%3!=1 or gcd(q,c)!=1 or not test(q):return
     if gcd(old,D)>1 and not(i<len(ends) and old==t//2*ends[i]):return
     if gcd(q,D//gcd(q,D))>1:return
     rec(i+1,v+(q,),c*q);return
    for birth in (False,True):
     if birth and (L<3 or L%2==0 or gcd(t-1,c)!=1 or not test(t-1)):continue
     z=v+(t-1,) if birth else v;H=G*t**len(z);P=prod(z)
     if 2*M*P<=N*H or 2*M*prod(x-1 for x in z)*(t-2)*(1<<A)>N*H*t*((1<<A)+1):continue
     if 2*M*P*(1<<A)<=N*H*((1<<A)+1):raise ValueError
     ns.append((z,c*(t-1) if birth else c))
   rec(0,(),used)
  states=ns
  if not ns:return L
 return 0
def check(*args):
 try:return scan(*args)
 except ValueError:return 0
if __name__=='__main__':
 for paths,ends in [([[3,11],[7,13,25]],[11,5]),([[3,11],[7,13],[79,157,313,625]],[11,13])]:
  print(next((b,check(paths,ends,5,b)) for b in range(2,65) if check(paths,ends,5,b)>0))
