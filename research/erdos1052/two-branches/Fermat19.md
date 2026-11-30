# The exponent in the branch through 19 is divisible by 16384

For a new unitary perfect n with at most two exceptional components, consider the branch with fixed paths [3,5,19,607], [7,223], [31,3967]. Let a be the exponent of 2 in n. Then 2^14 divides a. In addition to 2 through 13, the certificate excludes 15 through 19, 25, 27, 30, 36, 38, 39, 42, 52 and 77 as values of k = v2(a). The question whether the branch has any new solution remains open.

Together with Rough61.md this gives a lower bound for any new n in the entire subclass with at most two exceptional components: a ≥ 3046 and n has at least 1834 decimal digits. Larger numbers can still satisfy the necessary conditions. This is not an upper bound on a.

## Starting facts

Use the earlier two-exception forest and the abundance frontier F.py. In this branch a ≥ 202 and 4 divides a. Write d ≤ e for the two missing odd registers, counting exceptional paths, and S = 2^a+1. Every prime q dividing S supplies a terminal full component q^B with B = v_q(S) + v_q(de), by the product of the terminal components. All additional full components are 1 modulo 3. In particular B is even if q is 2 modulo 3. Full components are pairwise coprime. Following the predecessor of a component x means taking the odd part of x+1. There is at most one child at a full component, so two distinct terminal paths requiring missing predecessors use the two separate exceptional paths.

Deleting both exceptional paths, F.check on the three fixed paths and their open ends gives gap exponent 30. Restoring both multiplies abundance by at most (d/(d-1))². The exact rational comparison with (1+2^-30)/(1+2^-202) gives d ≤ D = 2^31+3. No global upper bound on e is assumed.

## Enumerating a missing predecessor below a specified cap

Fix a mandatory seed prime q = 1 modulo 4. For an arbitrary bound H, the code lists all possible stops h ≤ H on the predecessor chain of q^B, and tests for any unrestricted attachment to a root or a compatible fixed component. The exponent B ranges over all positive integers consistent with the residue modulo 3.

If B has an odd prime factor l, put x = q^(B/l). The first predecessor (x^l+1)/2 cannot be a prime power. Indeed the factors (x+1)/2 and (x^l+1)/(x+1) both exceed one. If they were powers of the same odd prime p, reduction of the alternating geometric sum modulo p would give p = l. Lifting then gives valuation one for the second factor, although that factor exceeds l. Consequently the first predecessor must be missing. This bounds B for a stop below H by q^B ≤ 2H.

For B = 2^j let s = v2(q-1) + j. Up to indices 1 ≤ i < s the actual predecessors, until a missing stop occurs, are

    h_i = 1 + (q^B - 1)/2^i.

Choose a small odd prime p for which 2 has order p-1 and the order of q is not a power of two. Such a p is found for every q used here. Then q^B differs from 1 modulo p for every j. In each run of p-1 consecutive indices there is an h_i divisible by p. If p already divides a fixed component, a single such hit above the largest fixed component is impossible as a full component. Otherwise two distinct such hits cannot both be full, by coprimality. Thus a missing stop occurs within L indices, where L is p-1 or 2(p-1), once s > L and q^B exceeds max(H,3967) times 2^L. Every one of these possible stops exceeds H. The growth bounds are monotone in j, so this proves termination of the exponent search.

For the smaller j values the code either traces the actual integers or supplies a modular obstruction at i < s. A predecessor above H, the small test primes, and all fixed components that is divisible exactly once by a test prime cannot be a full prime power. The same holds if it shares a prime with a fixed component. Stops before that obstruction also exceed H. An explicit trace tests possible missing stops before rejecting an integer as a full component. No compatible unrestricted attachment occurs in these searches.

## Two mandatory seed primes

If distinct primes q and Q divide S, and the traces just described both require a missing stop, one of their two stops is at most D. Try both choices. Freeze the suffix from that stop h to its sink, delete the other exceptional path, and obtain an abundance gap b ≤ 100. As in the previous deletion certificates, the remaining register must then be at most 2^b+1. Repeat the bounded-stop search with that cap for the other seed prime. Check compatible pairs against coprimality, register residues, the terminal valuations and the restored abundance frontier. Every pair is excluded. This argument needs divisibility by q and Q alone, regardless of how often they divide S.

For the listed k ≥ 5, NineteenPairs.json gives two primes dividing 2^(2^k)+1. That integer divides S because a/2^k is odd. For k = 2, 3, 4 the corresponding Fermat number q is itself prime (17, 257, 65537). If q divides a, the exponent 2^k q divides a with odd quotient. For each of the three cases, the table gives two distinct certified primes dividing 2^(2^k q)+1. Apply the same two-prime argument.

## The three simple Fermat seeds

It remains to treat k = 2, 3, 4 with q not dividing a. Now v_q(S) = 1 by lifting. The mandatory full power has even exponent B and q^(B-1) divides de. If B is not a power of two, its first predecessor is missing and is coprime to q. When q^(B-1) > D, this predecessor and the other register are both above D, a contradiction.

For B = 2^j, use the bounded initial segment of length L above. If h_i > D is a missing stop then the other register is at most D. Whenever q^B > 2^L, the q-valuation of h_i equals the q-valuation of 2^i-1, for i ≤ L (since q^B divides the other summand of its numerator). Hence q^(B-1) ≤ D times 2^L. This fails for every sufficiently large j. The finite modular obstructions use the same argument with s as a conservative upper bound on the index. For the surviving small B, trace without a register cutoff, freeze each possible suffix, and use the one-deletion bound to enumerate the other register with its exact q-valuation. The restored frontier excludes the two residual tests for q = 17. For q = 257 and 65537 the earlier filters already exhaust the cases.

## Replay and sources

Run python3 Fermat19.py from this directory with SymPy and assertions enabled. All prime factors used as seeds are verified recursively by Pocklington certificates, and their seed divisibility is verified by modular exponentiation. The earlier proofs give the fixed paths, initial exponent bound, deletion inequality, and exact integer abundance frontier. This addition is a computer-assisted proof for one subclass. It has not been checked in Lean.

The Fermat factor list and FactorDB supplied candidate factors. The replay does not contact either service.

- https://www.fermatsearch.org/factors/faclist.php
- https://factordb.com/api?query=2%5E2056%2B1
- https://factordb.com/api?query=2%5E1048592%2B1
