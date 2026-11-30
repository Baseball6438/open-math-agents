"""Replay from the published two-branches directory with Python, SymPy and g++."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from math import gcd
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory

from sympy import factorint, isprime, n_order, primerange

from F import check
from Input import inputs
from Target import prep, tracing, vp
from Tree import paths, states

D = 524291
E = 2**36 + 1
P = paths['61']
ROOT = Path(__file__).resolve().parent


def register_bounds():
    assert check(P, [43, 61], 1, 18)
    d = D + 1
    assert Fraction(d, d - 1)**2 * (1 + Fraction(1, 2**202)) < 1 + Fraction(1, 2**18)
    buf = StringIO()
    with redirect_stdout(buf):
        inputs('61', 18)
    fields = list(map(int, buf.getvalue().split()))
    assert fields[-4:] == [3, 43, 25, 61] and fields[4] == D
    Path('input').write_text(' '.join(map(str, fields[:-4] + [2, 43, 61])))
    ds = list(map(int, subprocess.check_output(['./event', 'input', '13', str(D)]).split()))
    assert len(ds) == 263
    oversized = []
    T = prep(P)
    for d in ds:
        ends = [x for x in (43, 61) if gcd(x, d) == 1] + [d]
        b = next(i for i in range(2, 101) if check(P, ends, d, i))
        if b <= 36:
            continue
        oversized.append(d)
        for p, v in factorint(d).items():
            order = int(n_order(2, p))
            if order % 8 == 4 and gcd(order, 15) == 1:
                continue
            t = 0
            while p**t <= 2**b + 1:
                stops, free = tracing(p**(v + t), d, T)
                if free or any(E < y <= 2**b + 1 and vp(y, p) == t for y in stops):
                    break
                t += 1
            else:
                break
        else:
            raise AssertionError(('unclosed register', d))
    assert len(oversized) == 18
    print('Register bounds checked; 263 candidates and 18 oversized boxes.', flush=True)


def close_terminal(q, v, *, inert=True):
    tested = 0
    for h, t, suffix in states('61', E, q, v, inert=inert):
        assert h != 'free', (q, v, suffix)
        augmented = P + [suffix]
        data = prep(augmented)
        components, interior = data[:2]
        def ends(register_product):
            return [x for x in (43, 61) if gcd(x, register_product) == 1]
        b = next(i for i in range(2, 101) if check(augmented, ends(h), h, i))
        upper = min(E if h <= D else D, 2**b + 1)
        stride = q**t * (1 if h % 5 == 0 else 5)
        if h % 25 == 0:
            continue
        for y in range(stride, upper + 1, 2 * stride):
            product = h * y
            if (y < 13 or y % 3 in (0, h % 3) or y in components or
                    product % 25 == 0 or gcd(interior, y) > 1 or vp(y, q) != t):
                continue
            if any(product % (x*x) == 0 for x in components):
                continue
            for p, z in factorint(product).items():
                order = int(n_order(2, p))
                if order % 8 == 4 and gcd(order, 15) == 1:
                    continue
                stops, free = tracing(p**z, h, data)
                if not free and y not in stops:
                    break
            else:
                assert check(augmented, ends(product) + [y], product, 202), (q, h, y)
                tested += 1
    return tested


def lift(q, b):
    assert isprime(q) and q % 3 == 2 and pow(2, b, q) == q-1
    v = 1
    while pow(2, b, q**(v+1)) == q**(v+1)-1:
        v += 1
    if v % 2 == 0:
        return Counter()
    counts = Counter(nodes=1, pairs=close_terminal(q, v))
    if 4*q < E:
        output = subprocess.check_output(['./ordered', str(4*q), str(E), bin(b*q)[2:]])
        for n in map(int, output.split()):
            if isprime(n) and pow(2, b, n) != n-1:
                counts.update(lift(n, b*q))
    return counts


def root(item):
    q, b = item
    counts = lift(q, b)
    assert counts['nodes'] > 0, ('even initial valuation', q)
    return counts


def verify():
    register_bounds()
    roots = []
    for q in primerange(7, D+1):
        if q % 12 != 5:
            continue
        order = int(n_order(2, q))
        if order % 8 == 4 and gcd(order, 15) == 1:
            roots.append((q, order//2))
    assert len(roots) == 5709 and len({b//2 for _, b in roots}) == 5478
    with ProcessPoolExecutor(4) as pool:
        counts = sum(pool.map(root, roots, chunksize=16), Counter())
    print('All 5709 roots excluded.', dict(counts), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    with TemporaryDirectory() as temp:
        for name in ('event', 'ordered'):
            subprocess.run(['g++', '-std=c++17', '-O3', str(ROOT/(name+'.cpp')),
                            '-o', str(Path(temp)/name)], check=True)
        os.chdir(temp)
        verify()
