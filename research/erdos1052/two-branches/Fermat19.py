"""Enumerate forced sink ancestors in the branch through 19, with unbounded large register."""
from fractions import Fraction
from functools import cache
from math import gcd, prod, isqrt
from pathlib import Path
import json

from sympy import n_order, primerange

from F import check, test
from Sieve import close
from Target import vp
from Tree import paths

P = paths['19']
FIXED = sum(P, [])
INTERIOR = prod(x for path in P for x in path[:-1])
DEN = prod(FIXED)
NUM = prod(x + 1 for x in FIXED)
CHILD = {x: y for path in P for x, y in zip(path, path[1:])}
D = 2**31 + 3
PRIMES = list(primerange(3, 3000))
ROOT = Path(__file__).resolve().parent


def v2(x):
    return (x & -x).bit_length() - 1


def ends(register_product):
    return [p[-1] for p in P if gcd(p[-1], register_product) == 1]


def trace(q, exponent, cap):
    value = q**exponent
    num, den = NUM, DEN
    suffix, stops = [], []
    while value > 1:
        if suffix and 13 <= value <= cap and gcd(value, INTERIOR) == 1 and value not in FIXED:
            stops.append((value, tuple(reversed(suffix)), exponent))
        if value in FIXED:
            assert suffix and CHILD.get(value, suffix[-1]) != suffix[-1], ('free attachment', q, exponent)
            return stops
        if value % 3 != 1 or gcd(value, den) != 1 or not test(value):
            return stops
        den *= value
        num *= value + 1
        if num >= 2 * den:
            return stops
        suffix.append(value)
        value += 1
        value //= value & -value
    raise AssertionError(('unrestricted root', q, exponent))


@cache
def chain_length(q):
    for p in PRIMES:
        if q % p == 0 or int(n_order(2, p)) != p - 1:
            continue
        order = int(n_order(q, p))
        if order & (order - 1):
            return (p - 1) * (1 if DEN % p == 0 else 2)
    raise AssertionError(('no auxiliary prime', q))


def obstruction(q, j, cap):
    exponent = 2**j
    bound = max(cap, max(FIXED), max(PRIMES))
    for i in range(1, v2(q-1) + j):
        if q**min(exponent, 100) <= bound * 2**i:
            break
        for p in PRIMES:
            if q % p == 0:
                continue
            z = (pow(q, exponent, p*p) + 2**i - 1) % (p*p)
            if z % p == 0 and (DEN % p == 0 or z != 0):
                return True
    return False


@cache
def short_stops(q, cap):
    stops = []
    exponent = 1
    while q**exponent <= 2*cap:
        if exponent & (exponent - 1) and (q % 3 == 1 or exponent % 2 == 0):
            stops.extend(trace(q, exponent, cap))
        exponent += 1
    length = chain_length(q)
    j = 0
    while (v2(q-1) + j <= length or
           q**min(2**j, 100) <= max(cap, max(FIXED)) * 2**length):
        if (q % 3 == 1 or j > 0) and not obstruction(q, j, cap):
            stops.extend(trace(q, 2**j, cap))
        j += 1
    return tuple(stops)


def exclude_pair(first, second):
    checks = 0
    for q, other in ((first, second), (second, first)):
        for h, suffix, exponent in short_stops(q, D):
            augmented = P + [list(suffix)]
            gap = next(b for b in range(2, 101) if check(augmented, ends(h), h, b))
            for g, tail, power in short_stops(other, 2**gap + 1):
                if h % 3 in (0, g % 3) or gcd(prod(suffix), prod(tail)) != 1:
                    continue
                frozen = augmented + [list(tail)]
                product = h * g
                components = sum(frozen, [])
                interior = prod(x for path in frozen for x in path[:-1])
                if h in components or g in components or gcd(product, interior) > 1:
                    continue
                if product % q**exponent == 0 or product % other**power == 0:
                    continue
                assert check(frozen, ends(product), product, 202), (q, other, h, g)
                checks += 1
    return checks


def exclude_simple_seed(q, k):
    # q is inert, occurs exactly once in the seed, and has odd register valuation B-1.
    length = chain_length(q)
    maxsmall = 0
    while q**maxsmall <= D:
        maxsmall += 1
    exponents = {b for b in range(2, maxsmall+1, 2) if b & (b-1)}
    j = 1
    while v2(q-1) + j <= length or q**min(2**j - 1, 90) <= D * 2**length:
        b = 2**j
        if q**min(b-1, 90) <= D * 2**(v2(q-1)+j) or not obstruction(q, j, D):
            exponents.add(b)
        j += 1
    checks = 0
    for b in sorted(exponents):
        for h, suffix, _ in trace(q, b, q**b):
            t = b - 1 - vp(h, q)
            if t < 0 or (h > D and q**t > D):
                continue
            # close uses the one-deletion bound, below 2^84, on the other register.
            n, _ = close('19', k, q, 1, h, t, list(suffix), 2**201)
            checks += n
    return checks


def verify():
    assert check(P, ends(1), 1, 30)
    d = D + 1
    assert Fraction(d, d-1)**2 * (1+Fraction(1, 2**202)) < 1+Fraction(1, 2**30)
    pairs = json.loads((ROOT/'NineteenPairs.json').read_text())
    certificates = json.loads((ROOT/'NineteenCert.json').read_text())

    @cache
    def prime(n):
        if n == 2:
            return
        f = 1
        for key, (a, g) in certificates[str(n)].items():
            p = int(key)
            assert 1 < p < n and a > 0
            prime(p)
            f *= p**a
            assert pow(g, n-1, n) == 1 and gcd(pow(g, (n-1)//p, n)-1, n) == 1
        assert (n-1) % f == 0 and f*f > n

    ks = sorted(map(int, pairs))
    assert set(range(2, 14)) <= set(ks)
    for k in ks:
        b = 2**k
        if k <= 4:
            seed = 2**b+1
            assert all(seed % p for p in range(2, 1 + isqrt(seed)))
            assert seed % 3 == 2
            print('Single seed', k, exclude_simple_seed(seed, k))
            b *= seed
        q, other = pairs[str(k)]
        assert q != other
        for p in (q, other):
            prime(p)
            assert p % 4 == 1 and pow(2, b, p) == p-1
        print('Pair', k, exclude_pair(q, other))
    print('Excluded valuations:', ks)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    verify()
