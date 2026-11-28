from pathlib import Path
from math import gcd,prod
from verify_pell import C,primes_up_to,power
import json
D=Path(__file__).parent
wheel=prod(primes_up_to(1000))
z=(24,5)
for exp in (2**1208,3**765,wheel):
    z=power(z,exp)
pts=[z]
for j in range(1001):
    for k in range(1000*j,1000*j+1000):
        if gcd(k,wheel)==1:
            z=power(z,k)
    pts.append(z)
assert gcd(C,z[0]+C-1)==1
(D/'wheelpoints.json').write_text(json.dumps(pts))
