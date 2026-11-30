from fractions import Fraction as R
from math import prod
from Tree import paths
from sympy import factorint
def inputs(tag,B):
 P=paths[tag];V=sum(P,[]);C=prod(R(x+1,x) for x in V);z=2/C-1;U=2**60
 # z-z^2/2+z^3/3-z^4/4 <= log(2/C) <= z-z^2/2+z^3/3
 a=z-z*z/2+z**3/3;lo=int(U*(a-z**4/4))-2**29-1;hi=int(U*a)+1
 I=prod(set(p for path in P for x in path[:-1] for p in factorint(x)));ps=sorted(set(p for x in V for p in factorint(x)))
 # Fixed prime bases and full component values can differ (25,121).
 print(I,lo,hi,int(C/(2-C))+1,2**(B+1)+3,len(ps),*ps,len(P),*[p[-1] for p in P])
if __name__=='__main__':
 import sys;inputs(sys.argv[1],int(sys.argv[2]))
