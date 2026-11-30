# Classification with one distinct missing predecessor

The unitary perfect numbers with **at most one distinct missing predecessor** are exactly **6, 60, 90 and 87360**, even when arbitrarily many exceptional components are allowed. Among them only 90 has a missing predecessor, namely 3. Consequently every other unitary perfect number needs at least two different missing predecessors. The fifth known example has missing predecessors 5 and 55.

For each odd prime dividing n, take its exact prime power q. Its predecessor is the odd part of q+1. A predecessor greater than 1 absent from the exact odd prime powers of n is called missing. This result concerns distinct values of that predecessor. The previous classification (Close19.md) bounds the number of components having missing predecessors. Three or more components can in principle share the same predecessor, and this is the additional case settled here.

This is a computer-assisted special-case proof. It does not supply the unrestricted uniform bound on the exponent of 2 required by R3.H2 and has not been checked in Lean.

## Setup

Say n is new if it differs from the five known examples. A unitary perfect n is even: for odd n the 2-adic valuation of the product of (q+1) over its exact prime powers leaves room for at most one prime, and a prime power is not unitary perfect. Write a=v₂(n), S=2^a+1. Suppose a new n has only one distinct missing predecessor d, repeated r times. Close19.md gives r≥3, and DistinctParents.md gives d<K=4(2^35+1)=137438953476. Distinct first children of d consume distinct positive exponents j in q+1=2^j d, so a+1≥r(r+1)/2 and a≥5.

Each full component can be used as a predecessor at most once. Cancelling the used components from the odd part of the unitary perfect identity shows that the terminal components have product S d^r. In particular every prime of Sd belongs to a terminal full power, and its exponent there is v_p(S)+r v_p(d). Each path starts at 1 or d and chooses at most one child per full component. An initial register can give rise to several paths, one per distinct birth exponent.

## Missing 3

If 3 is absent as a full component then DistinctParents.md forces d=3, v₃(n)>1000000, and a>499950000000. Thus no full power of 3 occurs below Q=2^80. Every possible full component below Q belongs to the finite graph obtained by starting at registers 1 and 3 and repeatedly adjoining candidates 2^j x−1 below Q. All components congruent to 2 modulo 3 are prime in this case (DistinctParents.md). The remaining candidates must be prime powers. The graph retains every prime and every eligible perfect power, allowing false positives. There are 1511 candidate vertices.

The log abundance of all odd components must be log(2)−log(1+2^(−a)). It is within one unit of log(2) at scale W=2^112. The verifier encloses W log(1+1/q) at every vertex by the alternating rational series. It processes vertices in increasing order. An ordinary vertex can be chosen only while its predecessor is selected and still has no selected child. Births from 1 or 3 are independent. Two vertices with the same prime base cannot both be chosen. For each subtree an upper bound is its vertex contribution plus the largest upper bound among its children. This bounds the contribution of every possible continuation because at most one child can be selected. At each skip or selection the verifier updates the bound for remaining siblings and other eligible subtrees.

There are at most 2·80 paths with a birth below Q. Each continuation whose first component is at least Q contributes at most 2/(Q−1) in log abundance, by the telescoping path bound of DistinctParents.md applied to that first component. For future births from each of 1 and 3 the first component is at least Q and the successive candidate values plus one double, so the total log per register is at most 4/(Q−1). The allowance (4·80+16)W/Q+2048 exceeds these combined tails. All cutoffs retain uncertainty. Even with this allowance, the interval search has no solution. Hence a new n with a single distinct missing predecessor has 3 as an exact full component.

## Terminal alternatives when 3 is full

Now 3 does not divide d, since otherwise 3^r divides n. If a is odd then 3|S, hence 3 is terminal. Every other full component is 1 modulo 3: a component that is 2 modulo 3 would require a predecessor divisible by 3, which cannot be d or an available full component. If a is even, 3 divides neither S nor d and is nonterminal. It has one child y, necessarily the only full component 2 modulo 3. Moreover y=3·2^j−1 is prime: for an odd exponent e>1 the odd quotient (p^e+1)/(p+1) exceeds 3 and cannot divide 3·2^j.

If this y is terminal it divides S, since it is an exact prime to the first power and cannot divide d^r. For j≥3 it is 7 modulo 8, and the order of 2 modulo y divides the odd integer (y−1)/2. It therefore cannot divide S. At j=2 the order of 2 modulo 11 is 10 and requires a odd. Thus y=5.

For these two terminal alternatives freeze respectively the closed path [3] or [3,5]. The other full components are 1 modulo 3. The ordinary-only abundance O has a certified gap O<2/(1+2^(−g)), with g=4 or 8 respectively. By the distinct-parent estimate this gives d<4(2^g+1). Indeed the missing-path abundance M satisfies 1−1/M≤2/d. For a≥g+1 use the displayed gap and (1+2^(−a))OM=2. Otherwise M>1 has denominator dividing 2^a+1 by telescoping the ordinary paths. These bounds apply to the entire range of a. Test each odd d in the finite range coprime to the frozen components. Enumerating ordinary births together with arbitrary births from d at every level rules out the target at gap exponent 60, then at each smaller possible exact exponent a. No terminal alternative survives.

## Even exponent and nonterminal y

Every terminal component is now 1 modulo 3, and S is 2 modulo 3. The terminal product forces d=2 modulo 3 and r odd. Put k=v₂(a)≥1. The Fermat seed F_k=2^(2^k)+1 is 2 modulo 3 and divides S. It has a prime q=2 modulo 3 with odd valuation. There is such an initial q below K, by the following lifting argument.

Start with b=2^k. At each step b divides a with odd quotient and the current q has odd valuation in 2^b+1. If q does not divide a/b, its valuation in S stays odd. Its terminal exponent is even (all terminal components are 1 modulo 3), so q divides d. Otherwise pass to bq. The quotient (2^(bq)+1)/(2^b+1) is 1 modulo 3 and contains q exactly once by lifting. Reducing the alternating quotient modulo 2^b+1 shows that no other prime is common to the old factor. A fresh prime Q=2 modulo 3 has odd valuation in the quotient. Its order divides 2bq but not 2b, hence q divides the order and Q>q. This strictly increasing chain of primes dividing the fixed S ends at a prime dividing d. In particular the initial q≤d<K.

For k≥6 the initial q has order 2^(k+1) and q=1 modulo 8. Quadratic residuosity of 2 gives 2^(k+2) dividing q−1. The verifier sieves all q≤K congruent to 1 modulo 256 and 2 modulo 3, and tests the Fermat seed by repeated squaring for all possible k. The nine pairs it retains are exhaustively tested. For k=2,3,4,5 use the known explicit seed divisors 17,257,65537,641, respectively, with divisibility checked in the verifier.

### Tracing a compulsory terminal power

For each of these q, the terminal q^E has even exponent and q=5 modulo 12. If E has an odd prime factor l, write X=q^(E/l). The predecessor (X^l+1)/2 is not a prime power: both (X+1)/2 and (X^l+1)/(X+1) exceed one, a shared prime must be l, and lifting gives valuation one in the latter factor, which exceeds l. This predecessor is 1 modulo 3, so it cannot be the missing d. Hence E=2^j for j≥1.

Put s=v₂(q−1)+j. Up through indices 1≤i<s the predecessors are h_i=1+(q^E−1)/2^i. They are 1 modulo 3, greater than 1, and therefore all full. Choose an auxiliary odd prime p for which 2 is primitive and the order of q modulo p has an odd factor greater than one. The verifier finds such a p for each q used. Then q^E differs from 1 modulo p. Every run of p−1 consecutive indices contains a multiple of p among the h_i. Thus if s>2(p−1) two distinct full components share p, an impossibility. This bounds j with no restriction on the size of a.

For each remaining j either an h_i>p divisible exactly once by a small p contradicts the prime-power condition, or the verifier follows the actual integers. Before filtering a putative full ancestor it records every permissible missing stop (2 modulo 3 and less than K). A complete trace to register 1 is also recorded. For the nine sieve pairs and for 17,257,65537,641 there are no traces of either kind.

At k=1 the seed 5 has exactly two options. First, 25 can be the ordinary terminal of [7,13,25]. Then 5 cannot divide d since r≥3, so v₅(S)=2. Lifting gives 5|a and 10|a with odd quotient. Thus 41 divides S since 2^10+1=25·41. Its only trace requires d=53, with terminal suffix [211,421,841,1681]. But 53 divides d and must itself supply an even full terminal power. The same trace test excludes every such power of 53.

Second, 625 can terminate [79,157,313,625] from missing d=5. Its exponent is 4=r+v₅(S), forcing r=3. Freeze that suffix; only two additional births from 5 are available. The abundance frontier excludes a≥65 and the exact finite-budget checks exclude each smaller a=2 modulo 4. This exhausts the last alternative.

## Replay

Run `python3 SingleParent.py` from this directory with assertions enabled, SymPy and a C++17 compiler with unsigned 128-bit integer support. It rebuilds both C++ enumerators, generates the graph and log intervals from scratch, checks the terminal and seed cases, and replays the final finite budgets. The two new optional filters in DistinctParents.py retain its earlier behavior by default. The previous large-exponent and at-most-two-component results used as inputs are in DistinctParents.md and Close19.md respectively.
