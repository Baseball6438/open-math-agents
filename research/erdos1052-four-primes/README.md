# Four forced small primes when the exponent of two is 2 modulo 4

Let n be unitary perfect with 3 as its only repeated odd prime. Set a = v₂(n) and e = v₃(n). If a ≥ 14, a ≡ 2 (mod 4), e ≥ 12 and e ≡ 4 (mod 8), then 11, 17, 23 and 31 all divide n. In particular, this applies to the e = 764 branch. The pinned Lean 4.33.1 kernel verifies every numerical bound in the table. Python independently reproduces them with exact rational arithmetic. The following adaptation of the path argument is a mathematical proof. The transfer from the four numerical bounds to the divisors of n is given in the written proof below.

The path method and geometric cutoff are due to @ryansolves. The merged finite-set path lemma is by @adammcarter. For exponent 764, @heavydawson recorded the fixed 41-to-7 edge in desk note 191719. This calculation combines these facts with the source of 5 at the power of two.

## The three fixed incoming edges

A prime r ≥ 5 dividing n has exponent one. In the unitary-divisor product, exactly one prime-power component can supply r. The power of two supplies 5 since 2ᵃ ≡ −1 modulo 5. The power of three supplies 41 since 3⁴ ≡ −1 modulo 41 and e/4 is odd. The simple prime 41 supplies 7 since 41 + 1 = 42. Thus no simple-prime successor p+1 is divisible by 5 or 41. Among the simple-prime successors only 41+1 is divisible by 7.

## Bounding the simple-prime product when a prime is missing

Assume a candidate t from {11,17,23,31} is absent. Write P for the prime factors of n other than 2 and 3. Every prime divisor r ≥ 5 of p+1, for p in P, also belongs to P. In particular t divides none of these successors. Whenever p+1 has a prime divisor r ≥ 5, choose one and draw an edge from r to p. Each r occurs in at most one such edge because it has a unique source. Each p has at most one chosen predecessor. All edges increase because p ≥ 2r−1. Hence P is partitioned into ascending paths. A starting prime r has r+1 = 2ᵘ3ᵛ with u ≥ 1 and v ≥ 0.

A path starting at r contributes at most (r+1)/(r−1) to the product of (p+1)/p. This follows from the inequality ((r+1)/r)((p+1)/(p−1)) ≤ (r+1)/(r−1) for p ≥ 2r−1. The fixed sources refine three of these bounds. A path starting at 5 or 41 stops there. A path starting at 7 can only continue to 41 and then must stop. Its contribution is at most (8/7)(42/41).

For any other r, write the next prime p as kr−1 with k even. For k ≥ 32 the universal path cap is at most (32r)/(32r−2). For k < 32 consider each even k. Exclude p=t or any p where p+1 is divisible by 5,7,41 or t. The exception p=41 is impossible for this generic r, since the only prime ≥5 dividing 42 is 7. The case p=7 is also impossible as r ≥ 5. Only discard a candidate as composite if an integer prime through 251 divides it properly. All actual primes pass the trial. Multiply (r+1)/r by the largest retained bound, including the large-k bound, which exceeds one and covers a path that stops. Three levels suffice.

For 1 ≤ u ≤ 16 and 0 ≤ v ≤ 10, multiply the resulting bound for every candidate r=2ᵘ3ᵛ−1 that is at least 5, differs from t and passes trial division. The factors are at least one. For all remaining roots x=2ᵘ3ᵛ the excess over one is at most 2/(x−2) ≤ 4/x. The sum of the excesses is at most S = 6/2¹⁶ + 2/3¹⁰ by the two finite-geometric-series bounds, so their product contributes at most 1/(1−S). The loop uses the same rectangle and geometric tails as the [kernel-checked forced-five certificate](../erdos1052-forced-five).

| Absent prime | Strict upper bound on the simple-prime product |
| --- | --- |
| 11 | 1.875270 |
| 17 | 1.951547 |
| 23 | 1.993366 |
| 31 | 1.999527 |

The remaining two components multiply the simple-prime product by (1+2⁻ᵃ)(1+3⁻ᵉ). Even the largest bound in the table, multiplied by (1+2⁻¹⁴)(1+3⁻¹²), is strictly below two. Unitary perfection requires equality to two, so each of the four omissions is impossible.

Reproduce all eight strict inequalities with `python3 support_bound.py`. The computation allows composite candidates when trial division cannot exclude them. This can only increase the upper bound. The uniform upper bound on a remains open.


## Lean arithmetic certificate

[SupportCertificate.lean](SupportCertificate.lean) defines the path weights. The 16 Table files prove 64 exact row products, one for each possible omission and exponent of two in the small rectangle. [FourBounds.lean](FourBounds.lean) combines them and checks the final deficit. The [axiom audit](audit.log) records all five results. From the pinned formal-conjectures project with Mathlib available, run the following commands.

```sh
certdir=/absolute/path/to/research/erdos1052-four-primes
lake env bash -c 'set -e; export LEAN_PATH="$1:$LEAN_PATH"; for f in "$1/SupportCertificate.lean" "$1"/Table*Part*.lean "$1/FourBounds.lean"; do lean -R "$1" -o "${f%.lean}.olean" "$f"; done' _ "$certdir"
```
