"""Replay the elimination of the last two-exception configuration (with assertions on)."""
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction
from functools import cache
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

from sympy import factorint, isprime

from F import check, test
from Fermat19 import short_stops, ends, P, D

ROOT = Path(__file__).resolve().parent
FIXED = sum(P, [])
INTERIOR = prod(x for path in P for x in path[:-1])
CHILD = {x: y for path in P for x, y in zip(path, path[1:])}
DEN = prod(FIXED)
NUM = prod(x + 1 for x in FIXED)
LOWER = 2**40
UPPER = 2**80
W = 2**60
JOBS = 4


def log_target(scale, degree):
    """Alternating rational bounds on scale * log(2/C), rounded outwards."""
    x = Fraction(2*DEN, NUM) - 1
    assert 0 < x < 1 and degree % 2 == 0
    lo = sum((-1)**(j+1) * x**j / j for j in range(1, degree+1))
    hi = lo + x**(degree+1) / (degree+1)
    return int(scale*lo)-1, int(scale*hi)+1


def coarse_candidates():
    low, high = log_target(W, 12)
    loss = 2*W // LOWER
    minimum = NUM // (2*DEN-NUM) + 1
    assert minimum == 5057
    limit = D + 1
    for b in (12, 17, 24):
        floor = max(0, low-loss-2*W//2**b-2)
        row = [INTERIOR, floor, high, minimum, D, len(FIXED), *FIXED, len(P), *ends(1)]
        Path('input').write_text(' '.join(map(str, row)))
        lines = subprocess.check_output(['./Static19', 'input', '131072'], text=True)
        allowed = []
        for line in lines.splitlines():
            lo, hi = map(int, line.split())
            if lo <= high:
                allowed.append((max(0, low-hi-loss-2), high-lo+1))
        allowed.sort()
        assert allowed
        Path('ngap'+str(b)).write_text(''.join('%d %d\n' % v for v in allowed))
        if b == 24:
            min_gap = allowed[0][0]
            assert min_gap > 1
            limit = min(limit, W//(min_gap-1)+5)
            assert limit == D+1 or W//(limit-1)+1 < min_gap
    size = 20_000_000
    def scan(i):
        return subprocess.check_output(['./Path19', str(max(13,i*size)),
                                        str(min(limit,(i+1)*size))], text=True)
    with ThreadPoolExecutor(JOBS) as pool:
        return [int(s) for part in pool.map(scan, range((limit+size-1)//size))
                for s in part.split()]


def event_candidates(ds, exponent):
    low, high = log_target(2**112, 16)
    def scan(i):
        file = Path('registers'+str(i))
        file.write_text('\n'.join(map(str, ds[i::JOBS])))
        return subprocess.check_output(['./Events19', str(low-2**(113-exponent)),
                                        str(high), str(file)], text=True)
    with ThreadPoolExecutor(JOBS) as pool:
        return sorted(int(s) for part in pool.map(scan, range(JOBS)) for s in part.split())


@cache
def trace(value):
    num, den, previous = NUM, DEN, 0
    stops = []
    while value > 1:
        if previous and value >= 13 and gcd(value, INTERIOR) == 1 and value not in FIXED and value % 3:
            stops.append(value)
        if value in FIXED:
            return stops, not previous or CHILD.get(value, previous) == previous
        if value < 5057 or value % 3 != 1 or gcd(value, den) != 1 or not test(value):
            return stops, False
        num *= value+1
        den *= value
        if num >= 2*den:
            return stops, False
        previous = value
        value += 1
        value //= value & -value
    return stops, True


def possible_register(d):
    strides = [1]
    explicit = False
    for p, z in factorint(d).items():
        if p % 32768 == 1:
            continue
        powers = []
        power = 1
        while power <= UPPER:
            stops, free = trace(p**z * power)
            if any(LOWER < e <= UPPER and d <= e and e % 3 not in (0, d % 3)
                   and e % power == 0 and e//power % p for e in stops):
                explicit = True
            if free or d in stops:
                powers.append(power)
            power *= p
        strides = [a*v for a in strides for v in powers if a*v <= UPPER]
    return explicit or bool(strides)


def filter_chunk(ds):
    return [d for d in ds if possible_register(d)]


def close_large_registers():
    ds = coarse_candidates()
    assert len(ds) == len(set(ds)) == 414413
    assert event_candidates(ds, 80) == []
    with ProcessPoolExecutor(JOBS) as pool:
        reduced = sorted(d for chunk in pool.map(filter_chunk,(ds[i::JOBS] for i in range(JOBS)))
                         for d in chunk)
    assert len(reduced) == 14
    final = event_candidates(reduced, 40)
    assert len(final) == 8
    checks = []
    for d in final:
        assert isprime(d) and d % 4 == 1
        for h, suffix, exponent in short_stops(d, UPPER):
            assert h != d
            if not (LOWER < h <= UPPER and d <= h and h % 3 not in (0, d % 3)):
                continue
            registers = d*h
            depth = check(P+[list(suffix)], ends(registers)+[d], registers, 202)
            assert depth, (d,h,exponent)
            checks.append((d,h,depth))
    assert len(checks) == 2
    print('Large registers excluded:', len(ds), len(reduced), final, checks, flush=True)


def known_examples():
    values = [(6, 0), (60, 0), (90, 1), (87360, 0), (146361946186458562560000, 3)]
    for n, exceptions in values:
        factors = factorint(n)
        assert prod(p**v+1 for p,v in factors.items()) == 2*n
        full = {p**v for p,v in factors.items() if p != 2}
        odd_parts = [(q+1) // ((q+1) & -(q+1)) for q in full]
        assert sum(h != 1 and h not in full for h in odd_parts) == exceptions


def verify():
    known_examples()
    assert __debug__ and check(P, ends(1), 1, 30)
    assert Fraction(D+1, D)**2 * (1 + Fraction(1,2**202)) < 1+Fraction(1,2**30)
    for name in ('Static19','Path19','Events19','Roots19'):
        args = ['g++','-std=c++17','-O3',str(ROOT/(name+'.cpp'))]
        subprocess.run(args + (['-lgmp'] if name == 'Events19' else []) + ['-o',name],check=True)
    close_large_registers()
    result = subprocess.check_output(['./Roots19','40'], text=True)
    roots = sorted(tuple(map(int,row.split())) for row in result.splitlines())
    assert roots == [(18,13631489),(19,70525124609),(23,167772161)]
    for k,q in roots:
        assert isprime(q) and pow(2, 2**k, q) == q-1 and q%3 == 2
        assert short_stops(q, LOWER) == ()
    print('Every possible initial Fermat prime excluded.', roots, flush=True)


if __name__ == '__main__':
    with TemporaryDirectory() as work:
        os.chdir(work)
        verify()
