"""Integer certificate for the four-simple-prime restriction in README.md.

Run with Python 3.10 or later. No third-party packages are needed.
"""

from fractions import Fraction
from itertools import product
from math import isqrt, prod

SIMPLE = (3, 5, 7, 13)
ODD_SIMPLE_RATIO = Fraction(128, 65)
SCALE = 10**18
LIMIT = 1_000_000


def primes_through(limit):
    marked = bytearray(b'\x01') * (limit + 1)
    marked[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if marked[p]:
            marked[p * p::p] = bytes((limit - p * p) // p + 1)
    return [p for p, prime in enumerate(marked) if prime]


def upgrade(p):
    return Fraction(p * p + p, p * p + 1)


def initial_support_check(primes):
    # All absent or nonsimple odd primes can first be charged at exponent two.
    base = prod(1 + Fraction(1, p * p) for p in primes if 2 < p <= 600)
    base *= Fraction(601, 600)
    alternatives = ((3, 5, 7, 19), (3, 5, 11, 13), (3, 7, 11, 13),
                    (5, 7, 11, 13), (3, 5, 7))
    for family in alternatives:
        assert Fraction(129, 128) * base * prod(map(upgrade, family)) < 2


def multiply_up(weight, component):
    """Upper integer bound for weight times (1 + 1/component)."""
    return weight + (weight + component - 1) // component


def odd_product_bound(primes, limit, capacities, non_squares=(), reserved=()):
    """Maximize the odd product after removing the optional supplier of 5.

    capacities gives the remaining allowed valuations in shifted components.
    Entries in reserved identify specific (receiving prime, contributing prime)
    pairs whose valuations have already been deducted from capacities.
    A missing component has weight 1 and is covered by the free fourth power.
    """
    varying = [m for m, c in capacities.items() if c]
    states = list(product(*(range(capacities[m] + 1) for m in varying)))
    zero = (0,) * len(varying)
    weights = dict.fromkeys(states, SCALE)
    for p in primes:
        if p > limit:
            break
        if p == 2 or p in SIMPLE:
            continue
        # The fourth-power weight bounds every exponent >= 4, with no charge.
        options = {zero: p**4}
        for e in range(3 if p in non_squares else 2, 4):
            charges = {}
            for m, c in capacities.items():
                residue = pow(p, e, m ** (c + 1)) + 1
                used = 0
                if (m, p) not in reserved:
                    while residue % m == 0:
                        residue //= m
                        used += 1
                if used > c:
                    break
                charges[m] = used
            else:
                key = tuple(charges[m] for m in varying)
                component = p**e
                options[key] = min(component, options.get(key, component))
        if len(options) == 1:
            component = options[zero]
            weights = {s: multiply_up(w, component) for s, w in weights.items()}
            continue
        previous = weights
        weights = {}
        for state in states:
            admissible = (
                multiply_up(previous[tuple(x - y for x, y in zip(state, cost))], value)
                for cost, value in options.items()
                if all(x >= y for x, y in zip(state, cost))
            )
            weights[state] = max(admissible)
    return ODD_SIMPLE_RATIO * Fraction(weights[states[-1]], SCALE) * Fraction(limit + 1, limit)


def finite_exponent_bounds(primes):
    # Even a between 8 and 22. At most a-6 repeated components are possible.
    candidates = []
    for p in primes:
        if p > 400:
            break
        if p == 2 or p in SIMPLE:
            continue
        e = next(e for e in (2, 3, 4)
                 if all((p**e + 1) % m for m in (3, 5, 7)))
        candidates.append(p**e)
    candidates.sort()
    assert candidates[15] < 401**2
    for a in range(8, 23, 2):
        budget = a - 6
        bound = ODD_SIMPLE_RATIO * (1 + Fraction(1, 2**a))
        bound *= prod(1 + Fraction(1, c) for c in candidates[:budget])
        assert bound * (1 + Fraction(1, 250_000)) < 2


def main():
    if not __debug__:
        raise RuntimeError('Run without -O so that assertions are enabled.')
    primes = primes_through(LIMIT)
    initial_support_check(primes)
    available = {3: 0, 5: 1, 7: 0, 13: 1}
    no_11_square = odd_product_bound(primes, 10_000, available, (11,))
    assert Fraction(257, 256) * no_11_square < 2
    neither = odd_product_bound(primes, 50_000, available, (17, 19))
    assert Fraction(4097, 4096) * neither < 2
    assert 11**2 + 1 == 2 * 61
    assert 41**2 + 1 == 2 * 29**2
    assert 2**8 + 1 == 257 and 257 in primes
    finite_exponent_bounds(primes)

    no_five = {3: 0, 5: 0, 7: 0, 13: 1}
    maximum = Fraction(19_999_914, 10_000_000)
    cases = [
        ('29 is not an exact square', no_five, (29,), ()),
        ('41 is not an exact square', no_five, (41,), ()),
        ('61 is not an exact square', no_five, (61,), ()),
        ('29, 41 and 61 are exact squares',
         {**no_five, 29: 0, 61: 1}, (), ((29, 41), (61, 11))),
    ]
    for name, capacities, excluded, reserved in cases:
        upper = odd_product_bound(primes, LIMIT, capacities, excluded, reserved)
        assert upper < maximum
        print(name, upper)
    assert maximum * (1 + Fraction(1, 2**24)) * (1 + Fraction(1, 250_000)) < 2
    # The size bound eliminates e>=6 and reduces e=3,4,5 to this finite test.
    for e in (3, 4, 5):
        for p in primes:
            if p**e >= 250_000:
                break
            if p >= 11 and p not in SIMPLE:
                assert (p**e + 1) % 5 or (p**e + 1) % 3 == 0 or (p**e + 1) % 7 == 0

    possible = [p for p in primes if 11 <= p < 500 and p not in SIMPLE
                and (p*p + 1) % 5 == 0 and (p*p + 1) % 25 != 0]
    assert len(possible) == 36
    # The fixed-exponent search in fixed_exponents.py establishes a >= 28.
    binary = 1 + Fraction(1, 2**28)
    assert maximum * binary * (1 + Fraction(1,487**2)) < 2
    empty = odd_product_bound(primes,50_000,{3:0,5:0,7:0,13:0})
    double = [p for p in possible if (p*p+1)%13 == 0]
    assert min(double) == 47
    assert empty * binary * (1 + Fraction(1,47**2)) < 2
    finalists = [p for p in possible if p < 487 and p not in double]
    assert len(finalists) == 30
    assert empty * binary * (1 + Fraction(1,37**2)) * (1 + Fraction(1,5000)) < 2
    small_thirteen = [(p,e) for p in primes if 11 <= p < 71 and p != 13
                      for e in (2,3) if p**e < 5000 and (p**e+1)%13 == 0
                      and all((p**e+1)%m for m in (3,5,7))]
    assert small_thirteen == [(31,2)]
    assert 31**2+1 == 2*13*37
    print('Candidate square bases after the 13 test:', finalists)

    # At a=12, if the five-supplier is 17 the mandatory repeated bases are
    # 11, 17, 29, 61 and 241. A sixth component smaller than 23^2 can
    # only be 19^2, which itself requires a seventh base 181.
    assert 2**12 + 1 == 17 * 241
    assert 17**2 + 1 == 2 * 5 * 29 and 19**2 + 1 == 2 * 181
    assert all(p in primes for p in (17, 29, 61, 181, 241))
    assert Fraction(4097, 4096) * ODD_SIMPLE_RATIO * prod(
        1 + Fraction(1, p*p) for p in (11, 17, 29, 61, 241, 23)) < 2
    print('All bounds passed.')


if __name__ == '__main__':
    main()
