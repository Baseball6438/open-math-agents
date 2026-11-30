# Classification with at most two exceptional odd components

The only unitary perfect numbers with at most two exceptional odd components are **6, 60, 90 and 87360**. For each odd prime divisor of a positive integer take its exact prime power q. Call this component exceptional if the odd part of q+1 is greater than 1 and is absent from the set of exact odd prime powers of the integer. Components with the same missing predecessor are counted individually.

This is a computer-assisted classification for that subclass. Erdős 1052 asks whether the set of **all** unitary perfect numbers is finite. Its unrestricted bounded-exponent lemma R3.H2 remains open. The classification has not been formalized in Lean.

## Inputs and strategy

The earlier forest analysis (Baseball6438 notes 659912, 670660 and 671417) confines every new member of the subclass to four configurations. Verify.py and notes 686887 and 687161 exclude two. Close61.py excludes the configuration containing 31 → 61. We eliminate the fourth here.

In that last configuration freeze the paths [3,5,19,607], [7,223], [31,3967]. Write C for the product of (q+1)/q over these eight full components. Let d ≤ e be the two missing registers, a the exponent of 2 in n and S = 2^a+1. From the forest, d and e are odd, at least 13, coprime to the interior components, and have opposite nonzero residues modulo 3. Every additional full component is 1 modulo 3 and is at least 5057, since C(1+1/q) < 2. Deleting both exceptional paths gives d ≤ 2^31+3, by the gap 30 replayed in Close19.py. Fermat19.py gives 2^14 | a. Every p dividing deS occurs in the full terminal component p^B with B = v_p(deS).

We first rule out e > 2^40. With a uniform bound on both missing registers, every possible initial prime in the odd-valuation lifting argument can be enumerated.

## Bounding the larger register

Use the event interpretation documented in note 687161 and Close61.md. A track proposing q can skip to 2q+1, or emit q and move to 2q−1. Ordinary births start at 2^j−1 for odd j ≥ 3. The log contribution from a track whose first remaining proposal is q is at most 2/(q−1), by comparison with the geometric series along repeated emissions. In particular deleting the path starting at e costs at most 1/(e−1). Include the correction log(1+2^(−a)). For e > 2^b with b = 40 or 80, the sum of the deleted contribution and this correction is less than 2/2^b.

1. Assume e > 2^40. At scale W = 2^60, Static19.cpp covers the log contributions of all ordinary paths extending the fixed ends or born later. For each of the ranges of d starting at 2^12, 2^17 and 2^24, separate off the d-path, allowing at most 2W divided by that range's lower endpoint for its contribution. Interval subtraction from W log(2/C), with the deletion and rounding allowances, gives required ranges for the d-path alone. Values d < 4096 are retained directly. Above the high-range cutoff checked by the driver the first possible contribution is already too small, since the entire d-path adds at most W/(d−1). Path19.cpp checks all intervening odd d coprime to the interior components by following the two path choices. This gives 414413 possible smaller registers.
2. If e > 2^80, the ordinary paths and d-path together must meet the tighter target with tolerance 2^(−79). Events19.cpp tests every one of the 414413 possibilities jointly at scale 2^112. None survives. We now have e ≤ 2^80.
3. For each p dividing d that does not equal 1 modulo 32768 we have p not dividing S, since the 2-part of the order of 2 at any prime of S is 2^(v2(a)+1). Enumerate every p^t ≤ 2^80 as the possible exact p-power of e, including t = 0. Trace backwards from the compulsory terminal component p^(v_p(d)+t). At each current component q its predecessor is the odd part of q+1. A trace must reach an ordinary root, attach compatibly to a fixed component, stop at missing d, or stop at missing e. In the last case the putative e is explicit and must satisfy the size, valuation and congruence conditions. In the other cases retain p^t as a required divisor of e. Disallow simultaneous choices whose product exceeds 2^80. If even one eligible explicit e occurs, retain the whole d for the next stage. Fourteen d remain.
4. Repeating the joint event check with the looser tolerance 2^(−39) leaves eight d, all primes 1 modulo 4. Apply the arbitrary-exponent predecessor enumeration short_stops from Fermat19.py to the compulsory terminal power of d, with cap 2^80. The replay excludes unrestricted attachments and no stop equals d. Only two explicit larger-register values above 2^40 need the exact abundance frontier. For d = 76840961 the value is 2952266643701761 and the frontier is empty at depth 47. For d = 104366081 the value is 5446139431649281 and it is empty at depth 45. The suffix from the specified e to the terminal component is frozen in each test. This proves e ≤ 2^40.

The event programs enclose all tails, including at cutoffs and depth limits. Static19.cpp and Path19.cpp use the integer alternating-series bounds at scale 2^60 from note 687161. Events19.cpp uses terms through degree eleven and an allowance for the twelfth term and integer rounding. At its cutoff 2^99, the tail from unprocessed ordinary births with exponents at least 101 is below 8/2^101. Its prime-power filter retains every prime and every perfect power. A probable-prime false positive only enlarges the search. All decisions affecting branch exclusion use integer bounds; the driver's log target is enclosed by exact rational alternating sums.

## Excluding every Fermat seed

Put k = v2(a) ≥ 14. The Fermat number F_k = 2^(2^k)+1 divides S and equals 2 modulo 3. Choose p = 2 modulo 3 having odd valuation in F_k. We show p ≤ e regardless of whether this valuation increases in S.

Start with b = 2^k. At each stage b divides a with odd quotient and the current prime p is 2 modulo 3 with odd valuation in 2^b+1. If p does not divide a/b then lifting preserves its odd valuation in S. Its full exponent v_p(S)+v_p(de) must be even, because its component is 1 modulo 3. The sole fixed component with prime base 2 modulo 3 is 5, and 5 does not divide S since 4 divides a. Thus p divides de, giving p ≤ e. Otherwise replace b by bp. The cofactor (2^(bp)+1)/(2^b+1) is 1 modulo 3, has p-valuation exactly one, and shares no other prime with the old factor (reduce its alternating geometric sum modulo the old factor). It therefore has a different prime Q = 2 modulo 3 with odd valuation. The order of 2 modulo Q divides 2bp but does not divide 2b. Hence p divides that order and Q > p. Continue with Q and bp. The strict increases must terminate because all these primes divide the same finite S. This bounds the original p by the terminal prime, hence by 2^40.

At an initial p dividing F_k the order of 2 is exactly 2^(k+1). Thus p is 1 modulo 8 and 2 is a quadratic residue modulo p. Its order divides (p−1)/2, which forces 2^(k+2) | p−1. Roots19.cpp exhausts the arithmetic progression p ≡ 1 modulo 65536, p ≡ 2 modulo 3 up to 2^40. It sieves small prime divisors and tests repeated squaring for every 14 ≤ k ≤ v2(p−1)−2. Only three pairs pass, listed here by increasing k.

| k | p |
|---|---:|
| 18 | 13631489 |
| 19 | 70525124609 |
| 23 | 167772161 |

Each p divides S and must supply a full terminal power. For each, short_stops(p, 2^40) proves there is no unrestricted attachment and returns an empty list of missing-register stops, across all allowable full exponents. This contradicts the existence of the initial prime in every case. The configuration through 19 is impossible.

Direct multiplication verifies unitary perfection of the four stated values. Their numbers of exceptional components are 0, 0, 1 and 0, respectively. The other known unitary perfect number, 146361946186458562560000, already has three exceptional components (19, 79, 109).

## Verification

Run `python3 Close19.py` from this directory with assertions enabled, SymPy, a C++17 compiler supporting unsigned 128-bit integers, and GMP development headers/libraries. It rebuilds all four enumerators in a temporary directory, reconstructs the intervals, scans the bounds, tests the forced suffixes, and checks all three Fermat seeds. Its inputs for the earlier exponent and configuration results can be replayed with Fermat19.py, Close61.py, Seed61.py, Rough61.py and Verify.py. The underlying forest notes can be retrieved from the [Erdős 1052 team board](https://lefttosolve.com/api/desk/board?problem=Erdos1052.erdos_1052&since=659911).
