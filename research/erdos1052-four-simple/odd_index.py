"""Unconditional lower bounds for simple-prime counts and reciprocal tails."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod

from verify import primes_through, multiply_up, upgrade, SCALE

P = primes_through(20_000)
SMALL = [p for p in P if p >= 5]


def square_product(start, limit):
    w = SCALE
    for p in P:
        if start <= p <= limit:
            w = multiply_up(w, p*p)
    return Q(w,SCALE)*Q(limit+1,limit)


def tails():
    # At most one upgrading factor is retained per one of the first four
    # simple primes. Discard or charge all remaining simple primes separately.
    base = square_product(3,600)
    for first,a in [((3,7,13,19),11), ((5,7,11,13),9)]:
        # exp(1/12) <= 1 + 1/12 + (1/12)^2/(2*(1-1/36)).
        assert base * prod(map(upgrade,first)) * (1+Q(1,2**a)) * (1+Q(1,12)+Q(1,280)) < 2
    # A tail <=1/250000 adds at most this factor to the four-simple bounds.
    tail = Q(250_000,249_999)
    for first in [(3,5,7,19),(3,5,11,13),(3,7,11,13),(5,7,11,13),(3,5,7)]:
        assert base * prod(map(upgrade,first)) * Q(129,128) * tail < 2
    assert Q(1990865,1000000) * Q(257,256) * tail < 2
    assert Q(19_999_914,10_000_000) * (1+Q(1,2**24)) * tail < 2
    comp = sorted(p**next(e for e in (2,3,4) if all((p**e+1)%q for q in (3,5,7)))
                  for p in P if p <= 400 and p not in (2,3,5,7,13))
    assert comp[15]<401**2
    for a in range(8,23,2):
        assert Q(128,65)*(1+Q(1,2**a))*prod(1+Q(1,x) for x in comp[:a-6])*tail<2


def lower_counts():
    base = square_product(5,20_000)
    good = [p for p in SMALL if p%3 == 1]
    bad = [p for p in SMALL if p%3 == 2]
    assert base * Q(4,3) * (1+Q(1,2**11)) * prod(map(upgrade,good[:6])) < 2
    for j in range(9):
        ks = good[:8-j] + bad[:j]
        assert base * (1+Q(1,3**max(2,1+j))) * (1+Q(1,2**9)) * prod(map(upgrade,ks)) < 2

    # Only one nine-simple support even survives the first upper bound.
    survivors = []
    def visit(start, left, chosen, up, cost3, charges):
        if left == 0:
            if up * (1+Q(1,3**max(2,1+cost3))) >= 2:
                survivors.append(chosen)
            return
        for i in range(start, len(SMALL)-left+1):
            p = SMALL[i]
            if up * prod(map(upgrade,SMALL[i:i+left])) * (1+Q(1,3**max(2,1+cost3))) < 2:
                return
            if any((p+1)%q==0 and (charges[q] or (p+1)%(q*q)==0) for q in chosen):
                continue
            new = {q: c+int((p+1)%q==0) for q,c in charges.items()}
            new[p]=0
            z=p+1
            cost=0
            while z%3==0:
                cost+=1
                z//=3
            visit(i+1,left-1,chosen+(p,),up*upgrade(p),cost3+cost,new)
        raise AssertionError('Missing monotone cutoff on the next prime')
    visit(0,9,(),base*(1+Q(1,2**9)),0,{})
    assert survivors == [(5,7,11,13,17,19,23,31,37)]
    only = survivors[0]
    # The shifts at 5,11,17,23 plus the binary shift supply at least 3^6.
    caps={q:1 for q in only}
    for p in only:
        for q in caps:
            z=p+1
            while z%q==0:
                z//=q
                caps[q]-=1
    mods=[q**(c+1) for q,c in caps.items()]
    assert caps[5]==0 and (3**6+1)%5==0
    w=SCALE
    for p in SMALL:
        if p in only:
            continue
        # The shifts at 19 and 13 have already used 5 and 7.
        e=next((i for i in (2,3) if all((p**i+1)%q for q in mods)),4)
        w=multiply_up(w,p**e)
    assert Q(w,SCALE)*Q(20001,20000)*prod(1+Q(1,p) for p in only)*(1+Q(1,3**7))*(1+Q(1,512)) < 2


def many_without_five():
    tracked = (7,)
    maximum=Q(0)
    for k in range(len(tracked)+1):
        for fixed in combinations(tracked,k):
            caps={3:0,5:0,**{p:1 for p in fixed}}
            for p in fixed:
                for q in caps:
                    x=p+1
                    while x%q==0:
                        x//=q
                        caps[q]-=1
            if min(caps.values())<0:
                continue
            mods=[q**(c+1) for q,c in caps.items()]
            count=17-len(fixed) # At most 18 simple in total, including 3.
            w=SCALE
            for p in P:
                if p<=5 or p>5000 or p in fixed:
                    continue
                e=next((i for i in (2,3) if all((p**i+1)%m for m in mods)),4)
                if count and p not in tracked and all((p+1)%m for m in mods):
                    e=1
                    count-=1
                w=multiply_up(w,p**e)
            assert count==0
            bound=Q(w,SCALE)*Q(5001,5000)*Q(4,3)*(1+Q(1,2**11))*prod(1+Q(1,p)for p in fixed)
            maximum=max(maximum,bound)
    assert maximum < Q(19995,10000)
    print('18-simple upper bound without 9 or 25:', maximum)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    tails()
    lower_counts()
    many_without_five()
    print('All tail and count checks passed.')
