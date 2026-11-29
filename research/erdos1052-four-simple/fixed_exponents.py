"""Exact finite-component search for small binary exponents in the four-simple case.

The increasing-component bounds and the two-component identity follow the
fixed-count method of Dolcruz, credited in the accompanying proof.
"""

from functools import lru_cache
from itertools import chain
from math import gcd, isqrt, prod

from verify import primes_through


@lru_cache(None)
def factor(n):
    powers = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            powers[d] = powers.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        powers[n] = 1
    return powers


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def powers_of(p, exponent, low, high):
    x = p**exponent
    while x < low:
        x *= p
        exponent += 1
    while x <= high:
        yield p, exponent, x
        x *= p
        exponent += 1


def prime_power(x):
    """Return the base and exponent only for a proper prime power."""
    if x < 4:
        return None
    for k in range(2, x.bit_length()):
        low, high = 1, 1 << ((x.bit_length() + k - 1)//k)
        while low < high:
            mid = (low+high)//2
            if mid**k < x:
                low = mid+1
            else:
                high = mid
        if low**k == x and factor(low) == {low: 1}:
            return low, k
    return None


def free_powers(low, high):
    for p in primes_through(isqrt(high)):
        yield from powers_of(p, 2, low, high)


def smooth_options(low, high, caps, used, required):
    """An unforced last free base must have a shift over these primes."""
    pairs = list(caps.items()) + [(p, None) for p in required]

    def products(i, value):
        if i == len(pairs):
            if low < value:
                outcome = prime_power(value-1)
                if outcome and outcome[0] not in used and outcome[0] not in required:
                    yield outcome[0], outcome[1], value-1
            return
        p, maximum = pairs[i]
        j = 0
        while value <= high+1 and (maximum is None or j <= maximum):
            yield from products(i+1, value)
            j += 1
            value *= p
    yield from products(0, 1)


def count_states(a, q):
    # q^2 supplies 5. If 17 is not that supplier, 19 must be an exact square.
    fixed = {2:a, 3:1, 5:1, 7:1, 13:1, 11:2, q:2}
    if q != 17:
        fixed[19] = 2
    xvals = [p**e for p,e in fixed.items()]
    target_top = 2*prod(xvals)
    target_bottom = prod(x+1 for x in xvals)
    common = gcd(target_top, target_bottom)
    target_top //= common
    target_bottom //= common
    possible = {p for x in xvals for p in factor(x+1)}
    nodes = 0

    def visit(A, B, used, possible, low, k):
        nonlocal nodes
        nodes += 1
        # The unselected prime powers must have product of abundancies A/B.
        if k == 0:
            if A == B:
                raise ValueError(f'Exact completion: {used}')
            return
        if A <= B:
            return
        required = {p: valuation(B,p) for p in possible if B % p == 0}
        assert prod(p**e for p,e in required.items()) == B
        twos = valuation(A,2)
        if used.keys() & required.keys() or len(required)>k or twos<k:
            return
        gap = A-B
        if k == 1:
            x, remainder = divmod(B, gap)
            if not remainder and x >= low:
                result = prime_power(x)
                if result and result[0] not in used:
                    raise ValueError(f'Exact completion: {used}, {result}')
            return
        low = max(low, B//gap+1)
        if k == 2 and required:
            p = max(required)
            for _, e, x in powers_of(p,max(2,required[p]),low,(A*B+B)//gap):
                y, remainder = divmod(B*(x+1),gap*x-B)
                if not remainder and y>=low and gcd(y,x*prod(used))==1:
                    result = prime_power(y)
                    if result:
                        raise ValueError(f'Exact completion: {used}, {(p,e)}, {result}')
            return
        high = A*k//gap-1
        if low>high:
            return

        def can_reach(t):
            left, right = B, A
            for p,e in required.items():
                power = p**max(2,e)
                while power<t:
                    power *= p
                left *= power+1
                right *= power
            free = k-len(required)
            return left*(t+1)**free >= right*t**free

        if not can_reach(low):
            return
        if not can_reach(high):
            left,right=low,high
            while right-left>1:
                mid=(left+right)//2
                if can_reach(mid):
                    left=mid
                else:
                    right=mid
            high=left

        fixed_options = chain.from_iterable(
            powers_of(p,max(2,e),low,high) for p,e in required.items())
        if len(required)==k:
            options=fixed_options
        elif len(required)==k-1:
            caps={p:valuation(A,p) for p in used if A%p==0}
            caps[2]=twos-k+1
            options=chain(fixed_options,smooth_options(low,high,caps,used,required))
        else:
            options=free_powers(low,high)
        for p,e,x in options:
            if p in used or e<required.get(p,0):
                continue
            if valuation(x+1,2)>twos-k+1:
                continue
            if any((x+1)%r==0 and A%r for r in used):
                continue
            top,bottom=A*x,B*(x+1)
            common=gcd(top,bottom)
            visit(top//common,bottom//common,used|{p:e},
                  required.keys()|factor(x+1).keys(),x+1,k-1)

    for k in range(valuation(target_top,2)+1):
        visit(target_top,target_bottom,fixed,possible,2,k)
    return nodes


def eligible(a):
    from fractions import Fraction as F
    primes = primes_through(600)
    options = sorted(p**next(e for e in (2,3,4) if
                              all((p**e+1)%s for s in (3,5,7)))
                     for p in primes if p not in (2,3,5,7,13))
    assert options[a-8] < 601**2
    bound = F(128,65)*(1+F(1,2**a))*prod(1+F(1,x) for x in options[:a-7])
    return [p for p in primes if 11<=p<500 and p!=13 and
            (p*p+1)%5==0 and (p*p+1)%25 and bound*(1+F(1,p*p))>=2]


if __name__ == '__main__':
    for a in (16,20,24):
        for q in eligible(a):
            print(a,q,count_states(a,q),flush=True)
