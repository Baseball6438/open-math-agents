# Four simple odd primes in Erdős problem 1052

Let an odd prime be **simple** when it divides $n$ exactly once. Write $a=v_2(n)$, and write $p^e\parallel n$ for a prime power with exact exponent $e$.

**Partial theorem.** Suppose $n$ is unitary perfect, has at most four simple odd primes and is outside the five known examples. Then

1. Its simple odd primes are exactly $3,5,7,13$.
2. $a$ is a multiple of four and $a\ge16$.
3. $11^2\parallel n$, $61^2\mid n$, and at least one of $17^2\parallel n$ or $19^2\parallel n$ holds.
4. Exactly one prime-power component $p^e\parallel n$ has $5\mid p^e+1$. It has $e=2$, $p<500$, and $25\nmid p^2+1$. These conditions leave 36 candidate odd primes outside the simple set.

The proof uses integer inequalities in [verify.py](verify.py). [FiveSupplier.lean](FiveSupplier.lean) proves the small-component exponent test in Lean 4.33.1. The full partial theorem is a paper proof with an executable arithmetic certificate. The general finiteness question and the existence of a further example in this restricted family remain open here.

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

## Reproduction and scope

Run `python3 verify.py` and `lean FiveSupplier.lean`. An independent check of the four critical bounds is available in [crosscheck.py](crosscheck.py). It uses a different cutoff, rigorous logarithmic estimates, and direct selection of the best one or two prime contributions. The main Python program prints exact fractions and the 36 candidates. The Lean file uses the standard library and the pinned Lean version 4.33.1. Its theorem depends only on `propext` and `Quot.sound`.

The existing project reduction proves a classification with at most three simple odd primes. This argument treats the next possible count. It leaves the 36 square bases as necessary candidates, with the other exponents and the number of other primes still unrestricted. [Project reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean)
