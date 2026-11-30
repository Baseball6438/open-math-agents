"""Replay the exhaustive two-register certificate for the 31 -> 61 case."""
from bisect import bisect_right
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from fractions import Fraction
from functools import cache
from io import StringIO
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import struct
import subprocess

from sympy import factorint, n_order, primerange

from F import check, test
from Input import inputs
from Tree import paths

ROOT = Path(__file__).resolve().parent
P = paths['61']
V = sum(P, [])
M = prod(V)
N = prod(x + 1 for x in V)
INTERIOR = prod(x for path in P for x in path[:-1])
CHILD = {x: y for path in P for x, y in zip(path, path[1:])}
CHILD[25] = 0
D = 524291
E = 2**36 + 1
SPECIAL = 215
H = 2**34 + 1
W = 2**60
SMALL = tuple(primerange(3, 1523))
TEST_PRIMES = tuple(primerange(3, 400))


@cache
def factors(n):
    return tuple(factorint(n).items())


def valuation(n, p):
    t = 0
    while n % p == 0:
        t += 1
        n //= p
    return t


def ends(d):
    return [x for x in (43, 61) if gcd(x, d) == 1]


@cache
def seed_possible(p):
    if p < 6093 or p % 12 != 1:
        return False
    order = int(n_order(2, p))
    return (order % 8 == 4 and all(order % r for r in SMALL)
            and all(r % 8 in (1, 3) for r, _ in factors(order // 4)))


@cache
def trace(x):
    used, num, previous = M, N, 0
    stops = []
    while x > 1:
        if previous and x >= 13 and gcd(INTERIOR, x) == 1 and x not in V and x % 3:
            stops.append(x)
        if x in V:
            return tuple(stops), not previous or CHILD.get(x, previous) == previous
        if x % 3 != 1 or gcd(x, used) != 1 or not test(x):
            return tuple(stops), False
        used *= x
        num *= x+1
        if num >= 2*used:
            return tuple(stops), False
        previous = x
        x += 1
        x //= x & -x
    return tuple(stops), True


def shape(d, e, bound):
    return (d <= e <= bound and e % 2 and e % 3 not in (0, d % 3)
            and e not in V and gcd(e, INTERIOR) == 1 and d*e % 5 == 0 and d*e % 25 != 0)


def restored(d, e, seeded_d):
    # If a nonseed sink has no possible trace, the pair is already excluded.
    for p, z in factors(d*e):
        if p == 5 or ((seeded_d or d % p) and seed_possible(p)):
            continue
        x = p**z
        stops, free = trace(x)
        if x in (d, e) or (not free and d not in stops and e not in stops):
            return 0
    assert check(P, ends(d*e)+[d, e], d*e, 3046), (d, e)
    return 1


def register_options(d, bound, ignore_possible_seeds=False):
    strides = [1 if d % 5 == 0 else 5]
    explicit = set()
    for p, z in factors(d):
        if p == 5 or (ignore_possible_seeds and seed_possible(p)):
            continue
        choices = []
        power = 1
        while power <= bound:
            stops, free = trace(p**z * power)
            explicit.update(e for e in stops if shape(d, e, bound)
                            and e % power == 0 and (e//power) % p != 0)
            if free or d in stops:
                choices.append(power)
            power *= p
        strides = [a*b for a in strides for b in choices if a*b <= bound]
    return strides, explicit


def reachable(d, bound):
    todo = [1, 43, 61, d]
    seen = set()
    values = {43, 61}
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        y = 2*x-1
        while y <= bound:
            if y >= 1681 and y % 3 == 1 and gcd(y, M) == 1 and test(y):
                values.add(y)
                todo.append(y)
            y = 2*y+1
    return sorted(y for y in values if y <= bound and gcd(y, 5*d) == 1)


def products(base, blocks, bound):
    def extend(v, start):
        yield v
        for i in range(start, len(blocks)):
            x = blocks[i]
            if v*x > bound:
                break
            if gcd(v, x) == 1:
                yield from extend(v*x, i+1)
    return extend(base, 0)


def v2(x):
    return (x & -x).bit_length()-1


@cache
def obstruction_length(p):
    for l in TEST_PRIMES:
        if p % l and int(n_order(2, l)) == l-1:
            order = int(n_order(p, l))
            if order & (order-1):
                return (l-1) * (1 if M % l == 0 else 2)
    raise AssertionError(('no auxiliary prime', p))


def obstruction(p, j, bound):
    b = 2**j
    for i in range(1, v2(p-1)+j):
        if p**min(b, 50) <= max(bound, max(V), TEST_PRIMES[-1])*2**i:
            break
        for l in TEST_PRIMES:
            z = (pow(p, b, l*l) + 2**i - 1) % (l*l)
            if z % l == 0 and (M % l == 0 or z != 0):
                return True
    return False


@cache
def seeded_stops(p, bound):
    # p divides both S and d, so its full exponent is at least two.
    exponents = set()
    b = 2
    while p**b <= 2*bound:
        if b & (b-1):
            exponents.add(b)
        b += 1
    length = obstruction_length(p)
    j = 1
    while (v2(p-1)+j <= length or
           p**min(2**j, 50) <= max(bound, max(V))*2**length):
        if not obstruction(p, j, bound):
            exponents.add(2**j)
        j += 1
    rows = []
    for b in exponents:
        stops, free = trace(p**b)
        assert not free, (p, b)
        rows.extend((h, b) for h in stops if h <= bound)
    return rows


def deletion_bound(d, bound):
    for b in range(2, bound.bit_length()):
        if check(P, ends(d)+[d], d, b):
            return min(bound, 2**b+1)
    return bound


def fields():
    buf = StringIO()
    with redirect_stdout(buf):
        inputs('61', 18)
    f = list(map(int, buf.getvalue().split()))
    assert f[-4:] == [3, 43, 25, 61] and f[3] == 1681 and f[4] == D
    return f[:-4] + [2, 43, 61]


def band(b):
    f = fields()
    f[1] = max(0, f[1]+2**29-2**(61-b))
    name = 'band'+str(b)
    Path(name).write_text(' '.join(map(str, f)))
    ds = subprocess.check_output(['./event', name, '13', str(min(D, 2**(b+1)+1))])
    return b, list(map(int, ds.split()))


def bounds():
    result = {}
    with ThreadPoolExecutor(4) as pool:
        for b, ds in pool.map(band, range(3, 37)):
            for d in ds:
                if d % 25 and d not in V:
                    result[d] = min(E, 2**(b+1)+1)
    assert len(result) == 114865
    return result


def candidates215():
    x = 2 / prod(Fraction(q+1, q) for q in V) - 1
    lower = sum((-1)**(i+1)*x**i/i for i in range(1, 13))
    lo, hi = int(W*lower)-1, int(W*(lower+x**13/13))+1
    for b in (24, 27):
        f = fields()
        f[1:3] = [max(0, lo-2**(61-b)), hi]
        Path('staticinput').write_text(' '.join(map(str, f)))
        raw = subprocess.check_output(['./Static215', 'staticinput', '4096'], text=True)
        intervals = []
        for line in raw.splitlines():
            a, z = map(int, line.split())
            if a <= hi:
                intervals.append((max(0, lo-z-1), hi-a+1))
        Path('gap'+str(b)).write_text(''.join('%d %d\n' % t for t in sorted(intervals)))

    # Generate all p = 12n+1, up to H, passing the necessary order test.
    stop = H//12 + 1
    step = 4000000
    def chunk(lo):
        name = 'primes'+str(lo)
        with open(name, 'wb') as f:
            subprocess.run(['./RegisterPrimes', str(lo), str(min(stop, lo+step))], stdout=f, check=True)
        return name
    with ThreadPoolExecutor(4) as pool:
        names = list(pool.map(chunk, range(0, stop, step)))
    # Six million is already above H/6093. The first chunk covers through 48 million.
    first = [p for p, in struct.iter_unpack('=Q', Path(names[0]).read_bytes())]
    assert first == sorted(set(first)) and step*12 > 13421773 and step*12 > H//6093
    blocks = sorted(set(reachable(SPECIAL, H//6093)) | {p for p in first if p <= H//6093})
    co = sorted(set(products(1, blocks, H//6093)))
    Path('cofactors').write_text(' '.join(map(str, co)))
    def scan(group):
        return list(map(int, subprocess.check_output(['./Path215', *group]).split()))
    with ThreadPoolExecutor(4) as pool:
        special = set(e for ys in pool.map(scan, [names[i::4] for i in range(4)]) for e in ys)
    return first, special


def verify():
    small, special = candidates215()
    cover = bounds()
    stats = Counter()
    for d, bound in cover.items():
        # First permit a non-5 seed prime in d.
        ps = [p for p, _ in factors(d) if seed_possible(p)]
        if ps:
            st, explicit = register_options(d, bound, True)
            for e in explicit:
                restored(d, e, True)
            if st:
                stats['seed-d'] += 1
                cap = deletion_bound(d, bound)
                for p in ps:
                    for h, b in seeded_stops(p, cap):
                        assert h != d
                        if shape(d, h, cap) and valuation(d*h, p) < b:
                            restored(d, h, True)

        # All non-5 factors of d are now nonseed primes.
        strides, pairs = register_options(d, bound)
        if strides:
            stats['open d'] += 1
            cap = deletion_bound(d, bound)
            blocks = reachable(d, cap//min(strides))
            for s in strides:
                pairs.update(e for e in products(s, blocks, cap) if shape(d, e, cap))
            if d == SPECIAL:
                assert cap == H and strides == [1]
                pairs.update(e for e in special if shape(d, e, cap))
            else:
                assert cap//min(strides) <= 13421773
                for s in strides:
                    for p in small[:bisect_right(small, cap//s)]:
                        if d % p:
                            step = s*p
                            pairs.update(e for e in range(step, cap+1, 2*step) if shape(d, e, cap))
        stats['pairs'] += len(pairs)
        for e in pairs:
            stats['restored'] += restored(d, e, False)
    assert stats['open d'] == 34 and stats['seed-d'] == 305
    print('31 -> 61 excluded.', dict(stats), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    with TemporaryDirectory() as temp:
        for name in ('event', 'RegisterPrimes', 'Static215', 'Path215'):
            subprocess.run(['g++', '-O3', '-std=c++17', str(ROOT/(name+'.cpp')),
                            '-o', str(Path(temp)/name)], check=True)
        os.chdir(temp)
        verify()
