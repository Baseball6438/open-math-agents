"""Independently check the Pell-unit obstruction using arithmetic in Z[sqrt(23)]/C."""
from math import gcd, isqrt
from sys import argv
C=(3**764+1)//82
def primes_up_to(bound):
    sieve=bytearray(b'\x01')*(bound+1)
    for p in range(2,isqrt(bound)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((bound-p*p)//p+1)
    return [q for q in range(2,bound+1) if sieve[q]]
def mul(x,y):
    a,b=x
    c,d=y
    return ((a*c+23*b*d)%C, (a*d+b*c)%C)
def power(x,k):
    ans=(1,0)
    for bit in bin(k)[2:]:
        ans=mul(ans,ans)
        if bit=='1':
            ans=mul(ans,x)
    return ans
def check(bound, simple=False):
    z=(24,5)
    for q in primes_up_to(bound):
        v=q
        if not simple or q in (2,3):
            while v*q<=C+1:v*=q
        z=power(z,v)
    assert (z[0]*z[0]-23*z[1]*z[1])%C==1
    trace=2*z[0]%C
    return trace, gcd(C,trace-2)
if __name__=='__main__':
    print(check(int(argv[1]), len(argv) > 2 and argv[2] == "simple"))
