"""Replay the classification for at most one distinct missing predecessor."""
from fractions import Fraction
from functools import cache
from math import gcd, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from sympy import isprime, n_order, perfect_power, primerange
from DistinctParents import forest, possible_power

ROOT = Path(__file__).resolve().parent
W = 2**112
LIMIT = 4*(2**35+1)


def log_interval(q):
    """Integer enclosure for W log(1+1/q), q>=5."""
    balance = Fraction(0)
    v = Fraction(W)
    j = 0
    while True:
        j += 1
        v /= q
        balance += v/j if j % 2 else -v/j
        if v < 1 and j % 2:
            return int(balance)-1, int(balance)+1


def target():
    # log(2) = 2 atanh(1/3). The remaining terms are bounded geometrically.
    partial = sum(Fraction(2*W, (2*i+1)*3**(2*i+1)) for i in range(50))
    tail = Fraction(2*W, 101*3**101)*Fraction(9, 8)
    return int(partial)-1, int(partial+tail)+1


def exclude_parent_three(binary):
    cutoff = 2**80
    @cache
    def children(x):
        q = 2*x-1
        outgoing = []
        while q < cutoff:
            if q > 3 and q % 3 and (isprime(q) or (q % 3 == 1 and perfect_power(q))):
                outgoing.append(q)
            q = 2*q+1
        return outgoing

    nodes = set()
    pending = children(1) + children(3)
    while pending:
        q = pending.pop()
        if q not in nodes:
            nodes.add(q)
            pending.extend(children(q))
    ordered = sorted(nodes)
    ids = {q:i for i,q in enumerate(ordered)}
    groups = {}
    rows = [f'80 {len(ordered)}']
    for q in ordered:
        h = q+1
        h //= h & -h
        assert h in (1,3) or h in ids
        power = perfect_power(q)
        base = int(power[0]) if power else q
        group = groups.setdefault(base, len(groups))
        rows.append(' '.join(map(str, (ids.get(h,-1), *log_interval(q), group))))
    rows.append(' '.join(map(str, target())))
    result = subprocess.check_output([binary],input='\n'.join(rows),text=True)
    empty, visits = map(int,result.split())
    assert empty == 0
    print('Missing 3 excluded',len(ordered),visits,flush=True)


def bounded_families():
    for frozen, gap, parity in [((3,),4,1), ((3,5),8,0)]:
        assert forest(gap,0,frozen)
        cap = 4*(2**gap+1)
        for d in range(5,cap,2):
            if gcd(d,prod(frozen)) != 1:
                continue
            assert forest(60,d,frozen,residue_one=True)
            for a in range(5 if parity else 6,60,2):
                initial = prod(q+1 for q in frozen)
                if a+1 < (initial & -initial).bit_length()-1 + 6:
                    continue
                assert forest(a,d,frozen,exact=True,residue_one=True)


@cache
def stops(q):
    assert isprime(q) and q%12 == 5
    aux = next(p for p in primerange(3,400) if q%p and n_order(2,p)==p-1
               and int(n_order(q,p)).bit_count()>1)
    results = []
    j = 1
    while True:
        exponent = 1 << j
        s = ((q-1) & -(q-1)).bit_length()-1+j
        if s > 2*(aux-1):
            break
        impossible = False
        for i in range(1,s):
            for p in primerange(3,100):
                residue = (pow(q,exponent,p*p)+(1<<i)-1)%(p*p)
                if residue % p == 0 and residue and q**min(exponent,60) > (p<<i):
                    impossible = True
                    break
            if impossible:
                break
        if not impossible:
            assert exponent*q.bit_length() < 100000
            x = q**exponent
            used = 1
            trail = []
            while x > 1:
                if x%3 == 2 and 5 <= x < LIMIT:
                    results.append((x,exponent,tuple(reversed(trail))))
                if (x%3 == 0 and x!=3) or gcd(x,used)!=1 or not possible_power(x):
                    break
                used *= x
                trail.append(x)
                x += 1
                x //= x & -x
            else:
                results.append((1,exponent,tuple(reversed(trail))))
        j += 1
    return results


def nonterminal_case(binary):
    lines = subprocess.check_output([binary],text=True).splitlines()
    seeds = [(int(k),int(q)) for k,q in (line.split() for line in lines)]
    assert len(seeds)==9
    for k,q in seeds:
        assert 6 <= k and q < LIMIT and isprime(q) and pow(2,2**k,q)==q-1
        assert not stops(q)
    for k,q in [(2,17),(3,257),(4,65537),(5,641)]:
        assert pow(2,2**k,q)==q-1 and not stops(q)
    assert stops(5)==[(1,2,(7,13,25)),(5,4,(79,157,313,625))]
    assert 1025 == 25*41 and stops(41)==[(53,2,(211,421,841,1681))]
    assert not stops(53)
    fixed = (79,157,313,625)
    assert forest(65,5,fixed,cap=2,allow_three=True)
    for a in range(2,65,4):
        assert forest(a,5,fixed,cap=2,exact=True,allow_three=True)
    print('Seed cases closed',seeds,flush=True)


if __name__ == '__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        binaries = []
        for name in ('SingleParentEvents','SingleParentSeeds'):
            dest = str(Path(tmp)/name)
            subprocess.run(['g++','-std=c++17','-O3',str(ROOT/(name+'.cpp')),'-o',dest],check=True)
            binaries.append(dest)
        exclude_parent_three(binaries[0])
        bounded_families()
        nonterminal_case(binaries[1])
        print('Every single-predecessor case excluded for a new unitary perfect number.')
