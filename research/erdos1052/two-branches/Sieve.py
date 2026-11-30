from Pair import *
from Target import vp
from fractions import Fraction as R
from sympy import n_order
def close(tag,k,q,v,h,t,path,E):
 P,en,b=prepare(tag,q,v,h,t,path)
 assert b and 2*b+1<202
 V=sum(P,[]);I=prod(x for p in P for x in p[:-1])
 Y=min(E,2**b+1)
 step=q**t;C=prod(R(x+1,x) for x in V)
 for p,z in factorint(h).items():
  m=int(n_order(2,p));part=m&-m
  if part==2**(k+1):continue
  x=p**z
  if x==h or (x not in V and (not x%3==1 or gcd(x,prod(V))>1 or C*(x+1)>=2*x)):
   if step%p:step*=p
 n=depth=0
 for y in range(step,Y+1,2*step):
  if y<13 or vp(y,q)!=t or y%3 in (0,h%3) or y in V:continue
  D=h*y
  if gcd(D,I)>1 or any(D%x**2==0 for x in V):continue
  if tag=='61' and D%5==0 and vp(D,5)!=2:continue
  if not possible(h,y,P,{path[-1]},4):continue
  i=check(P,en(D)+[y],D,202);assert i,(tag,h,y)
  n+=1;depth=max(depth,i)
 return n,depth
def run(E):
 G=[(k,q,v) for k in range(2,E.bit_length()) for q,v in nodes(E,k)]
 for tag in paths:
  n=l=depth=0
  for k,q,v in G:
   for h,t,path in states(tag,E,q,v):
    assert h!='free';x,i=close(tag,k,q,v,h,t,path,E);n+=x;depth=max(depth,i);l+=1
  print(tag,l,n,depth,flush=True)
if __name__=='__main__':run(2**32)
