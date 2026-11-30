"""Exact witness checks for the exclusion of all prime divisors below 1500."""
from functools import cache
from math import gcd, isqrt
from pathlib import Path
import json

from Seed61 import close_terminal

ROOT = Path(__file__).resolve().parent
SPLIT = {
    11: 397,
    19: 229,
    89: 1069,
    113: 58309,
    137: 206875670104957744917147613,
    283: 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061,
    379: 4549,
    443: 773339215189,
}


def load_table(filename):
    return {int(key): value for key, value in json.loads((ROOT / filename).read_text()).items()}


@cache
def small_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_primality(certificates):
    @cache
    def prime(n):
        if n == 2:
            return
        f = 1
        for key, (multiplicity, base) in certificates[n].items():
            p = int(key)
            assert 1 < p < n and multiplicity > 0
            prime(p)
            f *= p**multiplicity
            assert pow(base, n-1, n) == 1
            assert gcd(pow(base, (n-1)//p, n)-1, n) == 1
        assert (n-1) % f == 0 and f*f > n
    for p in SPLIT.values():
        prime(p)


def verify():
    witnesses = load_table('Rough61.json')
    candidates = {r for r in range(7, 1500) if small_prime(r) and r % 8 in (1, 3)}
    assert set(witnesses).isdisjoint(SPLIT)
    assert candidates == set(witnesses) | set(SPLIT)
    for r, w in witnesses.items():
        value = (4**r + 1)//5
        assert w > 1 and w % 3 == 2
        assert value % w == 0 and gcd(w, value//w) == 1
    print(len(witnesses), 'coprime-divisor certificates checked.')
    check_primality(load_table('RoughCert.json'))
    for r, p in SPLIT.items():
        assert p % 24 == 13 and pow(4, r, p) == p-1
        assert pow(4, r, p*p) != p*p-1
        pairs = close_terminal(p, 1, inert=False)
        print('Closed', r, 'using', p, 'with', pairs, 'final pairs.')
    first = next(n for n in range(1500, 1600) if small_prime(n) and n % 8 in (1, 3))
    assert first == 1523 and (4**first)**2 > 10**1833
    print('Every prime divisor of the odd exponent part is at least 1523.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    verify()
