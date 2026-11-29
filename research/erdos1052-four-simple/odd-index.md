# Restrictions for odd binary exponents and for small reciprocal tails

Let $n$ be a unitary perfect number outside the five known examples. Put $a=v_2(n)$. Order the odd primes with exponent exactly one in $n$ as $p_1<\cdots<p_k$ and let $T=\sum_{i>4}1/p_i$. An empty sum is zero. There is no restriction on the number or the exponents of the other prime factors.

| Condition | Necessary consequence |
|---|---|
| $4\nmid a$ | $T>1/250000$ |
| $a$ odd | $T>1/12$ and $k\ge8$ |
| $a$ odd and $9\mid n$ | $k\ge10$ |
| $a$ odd and $9\nmid n$, $25\nmid n$ | $k\ge19$ |

The inequalities are lower bounds. The question whether $a$ or the total number of components is uniformly bounded above remains open. [Exact integer verifier](odd_index.py)

## Small tails and the exponent of 2

Wall's lower bound of nine odd components, together with the binary valuation of the product identity, gives $a\ge8$. If $T\le1/250000$, all the simple primes beyond the first four are at least 250000. Their abundancy product is at most $250000/249999$. Indeed $\prod_i(1+t_i)\le1/(1-\sum_i t_i)$ for nonnegative $t_i$ of sum less than one, by multiplication or the geometric series.

Omit these additional simple components when bounding the rest of the odd product. The proof forcing the first four primes to be $3,5,7,13$ still works after multiplying each alternative upper bound by $250000/249999$. If there are fewer than four, use the three-prime upper bound. The same check forces $11^2\parallel n$ and then $61^2\mid n$. The small primes 11, 29, 41 and 61 cannot be additional simple components because each reciprocal already exceeds the entire allowed tail. [Four-prime bounds](README.md)

The binary exponent must be even because $5+1$ exhausts the single factor 3. If $a\equiv2\pmod4$, then $2^a+1$ exhausts the single factor 5. All remaining odd shifts avoid 3, 5 and 7. The four stripped odd-product bounds from the companion proof apply after omitting the tail components. The largest ceiling $1.9999914$ still gives a product strictly below two after multiplying by both $1+2^{-24}$ and $250000/249999$. For even $8\le a\le22$, the finite component-count bounds also remain strictly below two with the same extra tail factor. Thus $4\mid a$ whenever $T\le1/250000$.

## When the binary exponent is odd

Now 3 divides $2^a+1$. If 3 is simple, every other simple prime is 1 modulo 3, because a shifted prime congruent to 2 modulo 3 would supply a second factor of 3. The first four simple primes are therefore bounded below coordinatewise by $3,7,13,19$, padding shorter lists for purposes of the upper bound. Also $a\ge11$, since $a=9$ would already put $3^3$ in the binary shift. If 3 is repeated, the coordinatewise lower comparison is $5,7,11,13$ and $a\ge9$.

Use $U(p)=(p^2+p)/(p^2+1)$ for the gain from replacing an odd-prime square weight by a simple weight. Give just the first four primes their gains, and bound the remaining simple factors by $\exp(T)$. If $T\le1/12$, the exponential is at most $1+1/12+1/280$ because after the quadratic term the successive ratios are at most $1/36$. For each of the two four-prime comparisons, the program bounds the odd square product up to prime 600, multiplies by $601/600$ for the remaining tail, and applies the appropriate binary factor. Both bounds are strictly below two. This proves $T>1/12$.

When 3 is simple and $k\le7$, at most six additional primes receive upgrades. Use the six first primes congruent to 1 modulo 3 and at least 5. With $4/3$ for 3, the square product for all odd primes above 3 and $1+2^{-11}$ for the binary factor, the resulting bound is below two.

When 3 is repeated, let $j$ be the number of simple odd primes congruent to 2 modulo 3. Then $v_3(n)\ge\max(2,1+j)$ from the binary shift and those $j$ primes. For $k\le8$, use the first $j$ such primes and the first $8-j$ primes congruent to 1 modulo 3. Every one of the nine resulting bounds is below two.

For $k=9$ with 3 repeated, enumerate the nine simple primes in increasing order. For each prefix keep its exact contribution to the 3-adic valuation through the shifts, together with the single-copy allowance at each prime already chosen. The decreasing function $U$ bounds a continuation starting at $p$ by filling its remaining slots with the first available consecutive primes from $p$ upwards. Leaving the current 3-adic cost unchanged only increases this upper bound. Once the bound is below two, all larger next primes are covered. The verifier requires that such a monotone cutoff is actually reached at every prefix, so the finite prime table does not truncate the search. The only surviving support is $5,7,11,13,17,19,23,31,37$. Its shifts, together with the binary shift, require $v_3(n)\ge6$. Equality would cause $3^6+1$ and $19+1$ both to supply the simple prime 5, hence $v_3(n)\ge7$. Charging the square and cube options at the remaining simple-prime allowances puts this last product below two. This proves $k\ge10$ in this case and gives the general odd-index bound $k\ge8$.

## When 9 and 25 are both absent

Here 3 is simple, and 5 is absent: if 5 were present it would be simple, and $5+1$ would supply another 3. Every other component has a shift coprime to 15.

Assume $k\le18$. Split on whether 7 is simple. In the simple case its shift is 8, and every other shift must avoid $7^2$. In both cases the allowances at 3 and 5 are exhausted. For each other prime $p\ge7$, the largest possible repeated weight comes from the first of exponent 2 or 3 whose shift fits each allowance on its own, or from exponent 4 with no charge if neither fits. Write $e$ for this choice. Among the primes still eligible to be simple, upgrading the earliest ones maximizes the upper bound: for odd primes $p<q$,
$$
\frac{1+1/p}{1+1/p^e}\ \ge\ \frac{p^2+p}{p^2+1}
\ \ge\ 1+\frac1{p+2}\ \ge\ \frac{1+1/q}{1+1/q^{e(q)}} .
$$
The middle inequality holds for $p\ge3$. Fill the slots remaining after 3 and, when simple, 7 with these earliest eligible upgrades. Beyond 5000 the square tail is at most $5001/5000$. The verifier checks that every upgrade has been placed by then. The maximum over the two branches, including the binary component, is below $1.9995$. This contradicts the required value 2.
