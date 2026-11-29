"""Independent integer log-bound replay of the four critical product estimates."""

from fractions import Fraction
from itertools import product
from math import isqrt

LIMIT = 1_200_000
SCALE = 10**21


def odd_primes():
    # Index i represents 2*i+1.
    marked = bytearray([1]) * ((LIMIT + 1) // 2)
    for p in range(3, isqrt(LIMIT) + 1, 2):
        if marked[p // 2]:
            first = p * p // 2
            marked[first::p] = bytes(1 + (len(marked) - first - 1) // p)
    return [2*i + 1 for i in range(5, len(marked)) if marked[i] and 2*i+1 != 13]


def upper_log(d):
    # First three alternating terms give an upper bound on log(1+1/d).
    return -(-(SCALE * (6*d*d - 3*d + 2)) // (6*d**3))


def check(primes, non_square):
    base = 0
    improvements = {1: [], 2: [], 3: []}
    for p in primes:
        scores = {0: upper_log(p**4)}
        for e in (2, 3):
            if e == 2 and p == non_square:
                continue
            shift = p**e + 1
            if any(shift % q == 0 for q in (3, 5, 7, 169)):
                continue
            if non_square is None:
                if p != 41 and shift % 29 == 0:
                    continue
                if p != 11 and shift % (61**2) == 0:
                    continue
            mask = int(shift % 13 == 0)
            if non_square is None and p != 11 and shift % 61 == 0:
                mask += 2
            scores[mask] = max(scores.get(mask, 0), upper_log(shift-1))
        base += scores[0]
        for mask, score in scores.items():
            if mask and score > scores[0]:
                improvements[mask].append((score - scores[0], p))

    # Each of 13 and 61 can be used once. Assign both to one prime, or one
    # to each of two different primes. Only the top two per category matter.
    for mask, entries in improvements.items():
        improvements[mask] = sorted(entries, reverse=True)[:2] + [(0, 0)]
    bonus = max([gain for gain, _ in improvements[3]] + [
        u+v for (u,p), (v,q) in product(improvements[1], improvements[2])
        if not p or not q or p != q
    ])
    # 2 / (128/65) = 65/64. Compare to the six-term lower bound on its log.
    ceiling = Fraction(base+bonus, SCALE)
    ceiling += Fraction(1,LIMIT) + Fraction(1,2**24) + Fraction(1,250_000)
    target = sum(Fraction((-1)**(i+1), i*64**i) for i in range(1,7))
    if ceiling >= target:
        raise ArithmeticError('Upper bound reaches the target')
    print(non_square, 'certified log gap times 10^12, rounded down:', (target-ceiling)*10**12//1)


if __name__ == '__main__':
    primes = odd_primes()
    for non_square in (29, 41, 61, None):
        check(primes, non_square)
