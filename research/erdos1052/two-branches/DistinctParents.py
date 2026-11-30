"""Integer certificates for the distinct missing predecessor bounds."""
from functools import cache
from math import gcd, prod
from sympy import primerange

@cache
def possible_power(q):
    if q <= 1 or pow(2, q*(q-1), q) != 1:
        return False
    for p in (3,5,7,11,13,17,19,23,29,31,37,43,47,61,73,127):
        if q % p == 0:
            while q % p == 0:
                q //= p
            return q == 1
    return True


def forest(b, parent=0, frozen=(), cap=None, exact=False, *,
           residue_one=False, allow_three=False):
    """Return the level at which the outward cover is empty."""
    target = 1 << b
    starts = (1, parent) if parent else (1,)
    states = [((), prod(frozen), prod(q+1 for q in frozen), 0)]
    for level in range(1, 81):
        scale = 1 << level
        following = []
        for registers, den, num, count in states:
            def add(q, tracks, den, num, count):
                if residue_one and q % 3 != 1:
                    return None
                if not possible_power(q) or gcd(q, den) != 1:
                    return None
                if parent:
                    if q == parent or (q == 3 and not allow_three):
                        return None
                    if gcd(q, parent**3 // gcd(q, parent**3)) != 1:
                        return None
                    if parent == 3 and q % 3 == 0 and q < 27:
                        return None
                terminal = parent and gcd(q, parent) != 1
                return (tracks if terminal else tracks+(q,), den*q, num*(q+1), count)

            def extend(i, tracks, den, num):
                if i == len(registers):
                    yield (tracks, den, num, count)
                    return
                reg = registers[i]
                yield from extend(i+1, tracks+(2*reg,), den, num)
                chosen = add(2*reg-1, tracks, den, num, count)
                if chosen:
                    yield from extend(i+1, *chosen[:3])

            for prefix in extend(0, (), den, num):
                choices = [prefix]
                for root in starts:
                    additions = []
                    for tracks, u, n, m in choices:
                        if root == parent and cap is not None and m >= cap:
                            continue
                        entry = add(scale*root-1, tracks, u, n, m+int(root==parent))
                        if entry:
                            additions.append(entry)
                    choices.extend(additions)
                for tracks, u, n, m in choices:
                    if n >= 2*u:
                        continue
                    if exact:
                        weight = (n & -n).bit_length()-1
                        if weight > b+1 or n*(target+1) > 2*u*target:
                            continue
                        assert n*(target+1) != 2*u*target
                        if weight == b+1 or level >= b+1:
                            continue
                    else:
                        assert n*(target+1) < 2*u*target
                    full_births = parent and (cap is None or m < cap)
                    top = scale*parent if full_births else scale
                    bottom = top-2*parent-2 if full_births else scale-2
                    if bottom > 0 and (n*prod(tracks)*top*(target+1) <
                            2*u*prod(x-1 for x in tracks)*bottom*target):
                        continue
                    following.append((tracks, u, n, m))
        if not following:
            return level
        states = following
    raise AssertionError('cover remained open')


PRIMES = tuple(primerange(5, 100))
MODULUS = (1 << 256)*3*prod(p*p for p in PRIMES)


def small_obstruction(b):
    value = 3**b
    while value > 3:
        value += 1
        value //= value & -value
        if value <= 3:
            return False
        if value % 3 == 0:
            return True
        if value % 3 == 2:
            return (value+1)//((value+1) & -(value+1)) != 3
        if not possible_power(value):
            return True
    return False


def modular_obstruction(b):
    assert b >= 200
    value = pow(3,b,MODULUS)
    bits = 256
    for step in range(100):
        y = value+1
        shift = (y & -y).bit_length()-1
        bits -= shift
        if bits < 2:
            return False
        if step and value % 3 == 2:
            # Its parent retains value at least 3^b/2^256 > 3.
            return True
        value = y >> shift
        if value % 3 == 0 or any(value % p == 0 and value % (p*p) for p in PRIMES):
            return True
    return False


if __name__ == '__main__':
    assert __debug__
    depths = [forest(35),forest(5,5),forest(5,7),forest(5,3,(5,)),
              forest(40,3,(31,61,243),cap=4)]
    assert depths == [39,6,3,9,38], depths
    for a in range(5,40,2):
        forest(a,3,(31,61,243),cap=4,exact=True)
    for b in primerange(7,200):
        assert small_obstruction(b), b
    for b in primerange(200,1_000_001):
        assert modular_obstruction(b), b
    assert 3**200 > 100*(1<<256)
    assert 3**25 > 499_950_000_000
    assert 999_976*999_977//2-1 > 499_950_000_000
    assert 2**1000 > 10**301
    print('Empty forests at levels', depths, 'and all prime exponents through one million excluded.')
