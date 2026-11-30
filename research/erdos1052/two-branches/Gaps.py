from Tree import paths
from math import gcd
from F import check
import sys
def gap(tag,d):
 P=paths[tag];ends=[p[-1] for p in P if gcd(p[-1],d)==1]+[d]
 for a in [30,32,34,36,38,40,42,44,46,48,52,60,72,90,99]:
  if check(P,ends,d,a)>0:return a
 return 0
if __name__=='__main__':
 tag=sys.argv[1];offset=int(sys.argv[2]);ds=list(map(int,open('full'+tag)))
 for i,d in enumerate(ds):
  if i%3==offset:print(d,gap(tag,d),flush=True)
