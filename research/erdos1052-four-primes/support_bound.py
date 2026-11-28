"""Exact upper bound after omitting a small prime in the 764, a=2 mod 4 branch."""
from fractions import Fraction
from functools import cache
from math import isqrt, prod


def trial_divisors(cutoff):
    return tuple(t for t in range(2, cutoff + 1)
                 if all(t % d for d in range(2, isqrt(t) + 1)))


DIVISORS = trial_divisors(251)
TAIL_SUM = Fraction(6, 2**16) + Fraction(2, 3**10)


def passes_trial(n):
    return all(n == p or n % p for p in DIVISORS)


def path_cap(r):
    return Fraction(r + 1, r - 1)


def row_products(missing):
    @cache
    def weight(depth, r):
        if r in (5, 41):
            return Fraction(r + 1, r)
        if r == 7:
            return Fraction(8, 7) * Fraction(42, 41)
        if depth == 0:
            return path_cap(r)

        options = [path_cap(32 * r - 1)]
        for k in range(2, 32, 2):
            p = k * r - 1
            if p in (7, 41, missing):
                continue
            if any((p + 1) % d == 0 for d in (5, 7, 41, missing)):
                continue
            if passes_trial(p):
                options.append(weight(depth - 1, p))
        return Fraction(r + 1, r) * max(options)

    rows = []
    for u in range(1, 17):
        roots = (2**u * 3**v - 1 for v in range(11))
        rows.append(prod((weight(3, r) for r in roots
                          if r >= 5 and r != missing and passes_trial(r)), start=Fraction(1)))
    return rows


def omitted_bound(missing):
    return prod(row_products(missing)) / (1 - TAIL_SUM)


if __name__ == "__main__":
    upper_millionths = {11: 1875270, 17: 1951547, 23: 1993366, 31: 1999527}
    for missing, numerator in upper_millionths.items():
        b = omitted_bound(missing)
        upper = Fraction(numerator, 10**6)
        assert b < upper
        assert (1 + Fraction(1, 2**14)) * (1 + Fraction(1, 3**12)) * upper < 2
        print(f"Omitting {missing} gives a simple-prime product < {numerator}/1000000")
