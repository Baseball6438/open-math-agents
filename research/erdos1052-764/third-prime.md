# Extending the forced chain to a third prime

Let n be unitary perfect, suppose 3 is its only repeated odd prime, and suppose its exponent of 3 is 764 modulo 1528. Put C = (3⁷⁶⁴ + 1)/82. Under these hypotheses there exist primes p, q and r dividing n with p dividing C, q dividing p+1, q > 1,000,000, r dividing q+1, and r > 13. All three primes are distinct. The inequality r < q < p follows because each is an odd prime dividing the even successor of the preceding odd prime.

## Certificate

Choose p dividing C with Jacobi symbol (23/p) = −1. The unit U = 24+5√23 has order dividing p+1 modulo p. Since p is simple in n, p+1 divides 2n. For each prime q > 3 dividing p+1, its exponent in p+1 is one, q divides n, and its own successor q+1 divides 2n. In particular, every prime above 3 occurs in q+1 with exponent at most one.

Start an exponent M with the product of all primes up to one million, using for 2 and 3 their largest powers at most C+1 instead of their first powers. If a prime q > 1,000,000 dividing p+1 has no prime divisor above 13 in its successor, necessarily

    q+1 = 2ⁱ · 3ʲ · d,   i ≥ 1,   j ≥ 0,   d divides 5·7·11·13.

Enumerate exactly these forms up to q+1 = C+2. There are 7,251,591 candidates above the lower cutoff. Keep candidates q coprime to the product of primes up to 1000 for which 2 raised to q−1 is 1 modulo q. Each prime candidate passes both tests, by Fermat's little theorem. Multiply M by every retained candidate. Including a composite candidate preserves the divisibility argument.

If every large q dividing p+1 had no successor prime above 13, the prime powers in p+1 would all divide M. Thus p+1 would divide M, and the trace of U raised to M would be 2 modulo p. The calculation in `third13.log` gives gcd(C, trace−2) = 1. It follows that at least one large q has the required r. As r is odd and divides q+1, it also divides n.

## Reproduce

```sh
g++ -O3 -std=c++17 ThirdPrime.cpp -lgmpxx -lgmp -o thirdprime
./thirdprime 3
./thirdprime 13
```

The first invocation checks the smaller condition r > 3. It enumerates 457,818 candidates, retains 2,793 and gives gcd 1. The second invocation retains 63,232 out of 7,251,591 candidates and also gives gcd 1. The exponent and the resulting trace differ between the two invocations.

The third-prime numerical certificate is an external GMP calculation. The Lean file `ThirdPrimeRule.lean` states the arithmetic coverage and gcd hypotheses separately from the theorem deduced from them. The branches' required uniform bound on the exponent of 2 remains open.
