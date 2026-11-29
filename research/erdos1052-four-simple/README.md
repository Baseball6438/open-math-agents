# Four simple odd primes in Erdős problem 1052

Let an odd prime be **simple** when it divides $n$ exactly once. Write $a=v_2(n)$, and write $p^e\parallel n$ for a prime power with exact exponent $e$.

**Partial theorem.** Suppose $n$ is unitary perfect, has at most four simple odd primes and is outside the five known examples. Then

1. Its simple odd primes are exactly $3,5,7,13$.
2. $a$ is a multiple of four and $a\ge28$.
3. $11^2\parallel n$, $61^2\mid n$, and at least one of $17^2\parallel n$ or $19^2\parallel n$ holds.
4. Exactly one prime-power component $p^e\parallel n$ has $5\mid p^e+1$. It has $e=2$, $p<500$, and $25\nmid p^2+1$. The shifts supplying 5 and 13 are distinct. The certificate leaves 30 candidates for $p$. If $p$ differs from 17 and 23, then $31^2\parallel n$ supplies 13, and $37^2\mid n$.

The proof uses integer inequalities in [verify.py](verify.py). [FiveSupplier.lean](FiveSupplier.lean) proves the two small-component tests and independently checks the final 30-base list in Lean 4.33.1. The full partial theorem is a paper proof with an executable arithmetic certificate. The general finiteness question and the existence of a further example in this restricted family remain open here.

The same estimates give bounds for arbitrarily many simple primes. If $a$ is odd, at least eight odd primes occur exactly once. If also neither 9 nor 25 divides $n$, at least nineteen do. [General bounds and proof](odd-index.md)

## Forcing the four primes

The product identity for unitary perfection is

$$
2=\prod_{p^e\parallel n}(1+p^{-e}).
$$

An odd unitary perfect number would have at most one prime factor since every shifted odd component contributes a factor of two to $2n$. A single component and $n=1$ fail directly. For even $n$, each odd component costs at least one of the $a+1$ factors of two in $2n$. Wall proved that every additional unitary perfect number needs at least nine distinct odd components. Hence $a\ge8$. [Wall, *New unitary perfect numbers have at least nine odd components*](https://www.fq.math.ca/Scanned/26-4/wall.pdf)

Start with the product of $1+1/p^2$ over all odd primes. Making $p$ simple increases its factor by the ratio $U(p)=(p^2+p)/(p^2+1)$, decreasing for $p\ge3$. A missing prime only reduces the product. For any integer cutoff $N\ge2$, the omitted square factors have product at most

$$
\prod_{m>N}(1-m^{-2})^{-1}=(N+1)/N .
$$

If there are at most three simple odd primes, the largest upgrade is bounded by the one at $3,5,7$. With four, if the first three differ from $3,5,7$, the alternatives are dominated coordinatewise by $5,7,11,13$, $3,7,11,13$, or $3,5,11,13$. If the first three are $3,5,7$, a fourth prime $11$ or $17$ would contribute another factor of 3 in addition to $5+1$, contradicting simplicity of 3. Every remaining alternative to 13 is at least 19. The certificate at $N=600$ bounds all five alternative products, including the binary factor $129/128$, strictly below two. Thus the simple set is $S=\{3,5,7,13\}$ and its odd product is $128/65$.

The simple shifts exhaust the single copies of 3 and 7 in $2n$, via $5+1$ and $13+1$. In particular $3\nmid 2^a+1$, so $a$ is even. At most one copy of 5 and at most one copy of 13 can be supplied by all other shifts together.

## Exact upper bounds

For an outside prime $p$, a missing component or an exponent at least four contributes at most $1+1/p^4$. Allow this choice with no valuation cost. For exponents two and three use $1+1/p^e$ and charge the exact valuations of $p^e+1$ at the constrained primes. Reject a choice if it exceeds a valuation allowance. Congruences modulo $s^{c+1}$ suffice for an allowance $c$ at $s$.

For each vector of available allowances keep an upper bound on the product. Process each outside prime once. For each allowed choice multiply its factor by the previous bound with its charges deducted, and take the maximum. Start each entry at $10^{18}$. Multiplying an integer entry $w$ by $1+1/d$ is rounded upwards to $w+\lceil w/d\rceil$. Induction therefore bounds every actual product, including choices that skip primes. Divide by the initial scale, multiply by $128/65$, and apply the infinite tail bound above. The following decimal ceilings are rounded upwards.

- If 11 is missing or its exponent exceeds two, the allowances at $3,5,7,13$ are $0,1,0,1$. With $N=10{,}000$ the odd product is below $1.990865$, and multiplication by $257/256$ still gives less than two. Thus $11^2\parallel n$, and $11^2+1=2\cdot61$ implies $61^2\mid n$.
- If neither 17 nor 19 has exponent two, the same allowances through $N=50{,}000$ give an odd product below $1.998384$. This excludes $a\ge12$. The case $a=8$ already requires three repeated primes $11,61,257$, since $2^8+1=257$. The simple shifts use seven powers of two, leaving room for at most $a-6=2$ repeated primes. The exclusions of $a=10$ and of the other indices congruent to two modulo four follow below.

## Locating the component supplying 5

Delete from the odd product the component whose shift supplies 5, if such an odd component exists. Call the resulting odd product $D$, including the simple factors. The other outside shifts have allowances $0,0,0,1$ at $3,5,7,13$. For $N=10^6$ the certificate gives the following upper bounds.

| Case | Upper bound on $D$ |
|---|---:|
| 29 is missing or its exponent exceeds two | 1.997721 |
| 41 is missing or its exponent exceeds two | 1.998906 |
| 61 has exponent exceeding two | 1.999557 |
| 29, 41 and 61 all have exponent two | 1.9999914 |

In the last row $41^2+1=2\cdot29^2$ exhausts the allowance at 29, and $11^2+1=2\cdot61$ leaves only one more copy of 61. The contributing primes 41 and 11 are exempt from their respective residual tests. Both are 1 modulo 5 and neither can be the deleted supplier. If the deleted prime is another prime in a case distinction, omitting its factor is still covered by the free fourth-power bound. These four rows cover all possibilities.

For $a\ge24$ the last column implies

$$
 (1+2^{-a})\,D\,(1+1/250000)
 < (1+2^{-24})(1.9999914)(1+1/250000)<2.
$$

For even $8\le a\le22$, bound $D$ by its simple product times the largest $a-6$ allowable outside factors. This count follows from the seven factors of two already used by the four simple shifts. At each outside prime the smallest exponent at least two avoiding 3, 5 and 7 in the shift is one of $2,3,4$. The sixteen smallest admissible components occur at bases below 401, which the checker verifies by comparison with $401^2$. All eight possible even indices satisfy the same strict inequality with their actual binary factors.

Consequently an odd component supplying 5 must exist and must satisfy $p^e<250000$. The binary shift cannot supply another 5. For even $a$, this gives $4\mid a$ by the period of 2 modulo 5. The outside odd prime satisfies $p\ge11$ and $e\ge2$. If $e\ge3$, the size bound gives $p<63$ and $e<6$. Checking $5\mid p^e+1$, $3\nmid p^e+1$, and $7\nmid p^e+1$ rules out that finite box for primes in question. This deduction is also kernel-checked in the companion Lean file. Thus $e=2$, $p<500$, and exactly one factor 5 divides $p^2+1$.

Finally, if $a=12$, the binary shift forces the repeated primes 17 and 241. If the supplier is different from 17, then 17 cannot be an exact square, so 19 must be one. Its shift forces 181. The repeated primes $11,61,17,241,19,181$ and the separate supplier exceed the six allowed. The supplier is distinct from these six because only 17 among them has square congruent to $ -1\pmod5$. If 17 is the supplier, its shift forces 29. The five mandatory repeated bases are $11,17,29,61,241$. Any sixth component of size less than $23^2$ would have to be $19^2$, forcing a seventh base 181. Even giving the sixth component the full weight $1+1/23^2$ and giving the five mandatory bases their square weights, the total including the binary factor is below two. Hence $a\ge16$.

## Excluding the binary exponents 16, 20 and 24

Fix one of these exponents $a$ and the prime square $q^2$ supplying 5. After deleting $q^2$, at most $a-7$ repeated components remain. The same largest-component calculation as above leaves the candidates in the table. The increasing-component enumeration in [fixed_exponents.py](fixed_exponents.py) uses Dolcruz's method, specialized to a known binary component, four known simple primes, and a known square supplying 5. This implementation uses deterministic integer arithmetic throughout. [Dolcruz's fixed-count enumeration](https://github.com/Dolcruz/open-math-agents/blob/6c8e6b6287b31e68a8c27cc1cdbf1111486a024d/research/unitary625/unitary_fixed_count.py)

| $a$ | Eligible $q$ | Search states in the same order |
|---:|---|---|
| 16 | 17, 23 | 30, 12 |
| 20 | 17, 23, 37, 47 | 1,197, 53, 30, 21 |
| 24 | 17, 23, 37, 47, 53 | 30,181, 361, 89, 32, 47 |

Start with $2^a$, the four simple primes, $11^2$ and $q^2$. Include $19^2$ whenever $q\ne17$, since $17^2+1$ would otherwise supply an extra 5. Write the remaining required abundance as a reduced fraction $A/B$. Every prime power dividing $B$ must occur in the remaining components with at least that exponent. These primes cannot have been chosen already. Each remaining component costs at least one copy of 2 from $A$, so enumerate every remaining count $k$ between zero and $v_2(A)$.

When $A>B$ and $k\ge2$, put $h=A-B$. The least remaining component $x$ satisfies
$$
 B/h < x \le Ak/h-1 .
$$
The strict lower bound follows from $1+1/x<A/B$. For the upper bound, $B/A\ge(1-1/(x+1))^k\ge1-k/(x+1)$. For any prospective least value $t$, round each obligatory prime power up to the first of its powers at least $t$ and of exponent at least two. Assign all remaining slots the value $t$. If the resulting product falls below $A/B$, the whole interval from $t$ upwards is impossible. This test is monotone.

If every slot is obligatory, enumerate powers of just these bases. With one free slot, an optional base $p$ must have $p^e+1$ supported on selected and obligatory primes, since it is coprime to $p$. The exponents on selected primes cannot exceed their valuations in $A$. At 2 reserve at least one unit for each subsequent slot. Enumerating these possible shifts and retaining proper prime powers covers the free slot. With more free slots, enumerate all proper prime powers in the interval. Divide the target by each chosen abundancy and continue with larger components.

For one slot, the only possible value is $B/h$. With two slots and an obligatory prime, select its component $x$ without prescribing which of the two is larger. The identity $(hx-B)(hy-B)=AB$ gives $x\le(AB+B)/h$, and then $y=B(x+1)/(hx-B)$ is tested exactly. If there is no obligatory prime, the ordinary increasing search still applies. A complete exact match would raise an exception. All rows completed without one, so the next possible multiple of four is 28.

## The separate component supplying 13

Now $a\ge28$ and $4\mid a$. The binary shift cannot supply 13 because powers of $2^4$ modulo 13 cycle through 3, 9 and 1. The four simple shifts also miss 13, so an outside odd component must supply it.

When both 5 and 13 are unavailable to the other shifts, their remaining product, including $128/65$, is below $1.998054$ by the same certificate at cutoff $50{,}000$. If the two suppliers coincided, their square base would be at least 47 by the list of 36. Even restoring $1+1/47^2$ and the binary factor $1+2^{-28}$ leaves the product below two. This eliminates 47, 73, 83, 317 and 463. The earlier stripped-product ceiling $1.9999914$ also eliminates 487 now that $a\ge28$.

If the 5-supplier has base at least 37, restore its weight using $1+1/37^2$. Even a further factor $1+1/5000$ leaves the product below two, including the binary factor. The distinct component supplying 13 must therefore have size below 5000, must avoid 3, 5 and 7 in its shift, and must have exponent at least two. The unique possibility is $31^2$, since $31^2+1=2\cdot13\cdot37$. The prime 37 must itself be repeated. The only candidate bases below 37 are 17 and 23.


## Reproduction and scope

Run `python3 verify.py`, `python3 fixed_exponents.py` and `lean FiveSupplier.lean`. An independent check of the four critical bounds is available in [crosscheck.py](crosscheck.py). It uses a different cutoff, rigorous logarithmic estimates, and direct selection of the best one or two prime contributions. The main Python program prints exact fractions and the final 30 candidates. The Lean file uses the standard library and the pinned Lean version 4.33.1. Its three finite theorems depend only on `propext` and `Quot.sound`. The candidate-list theorem uses the transparent Boolean predicate `primeTrial`; below 487 this is complete trial division by every integer from 2 through one less than the input.

The existing project reduction proves a classification with at most three simple odd primes. This argument treats the next possible count. It leaves the 30 square bases as necessary candidates, with the other exponents and the number of other primes still unrestricted. [Project reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean)
