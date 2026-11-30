from Tree import paths,states,nodes
from F import check,test
from math import prod,gcd
from sympy import factorint
from Filter import possible
def prepare(tag,q,v,h,t,path):
 P=paths[tag]+[path]
 def en(D):return [p[-1] for p in P[:-1] if gcd(D,p[-1])==1]
 b=next((b for b in range(2,84) if check(P,en(h),h,b)>0),None)
 return P,en,b
def run(B):
 E=2**B;G=set(x for k in range(2,E.bit_length()) for x in nodes(E,k))
 for tag in paths:
  for q,v in sorted(G):
   for h,t,path in states(tag,E,q,v):
    assert h!='free'
    P,en,b=prepare(tag,q,v,h,t,path)
    print(tag,q,h,t,b,factorint(h),flush=True)
if __name__=='__main__':run(32)
