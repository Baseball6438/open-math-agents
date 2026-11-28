# A large forced prime for the exponent 764 in Erdős 1052

Let C = (3⁷⁶⁴ + 1)/82. Some prime p dividing C has a prime q dividing p+1 with q > 1,000,000. In a unitary perfect number n whose sole repeated odd prime is 3 and whose exponent of 3 is 764 modulo 1528, both p and q divide n. The result applies to both parities of the exponent of 2. The upper bound on the exponent of 2 sought by the two reduction lemmas remains open.

## Proof of the prime bound

C is 1 modulo 4 and 17 modulo 23. Quadratic reciprocity gives the Jacobi symbol (23/C) = (17/23) = −1. Multiplicativity supplies an odd prime p dividing C for which 23 is a quadratic nonresidue. In the quadratic field over the integers modulo p, the unit U = 24 + 5√23 has norm 576 − 575 = 1. Frobenius interchanges U and its conjugate, so U raised to p+1 is 1.

Take M to be the product of the largest powers of the primes up to 1,000,000 that are at most C+1. If the prime factors of p+1 were all at most 1,000,000, then p+1 would divide M. The trace of U raised to M would therefore be 2 modulo p. The exact calculation in `pell1m.log` gives gcd(C, trace − 2) = 1. This excludes such a p+1.

Write V(k) for the trace of the kth power of a norm-one unit with trace T. The identities V(2k) = V(k)² − 2 and V(2k+1) = V(k)V(k+1) − T give the computation using modular integers. Start at T = 48 and raise the unit successively to each prime power. The prime sieve produces 78,498 prime powers. Integer comparisons on both sides check the maximality of every power.

## Transfer to unitary perfect numbers

Write e for the exponent of 3 in n. The congruence makes e an odd multiple of 764, so p divides 1+3ᵉ. Every odd prime dividing a factor in the unitary divisor sum product divides 2n and hence n. Since p is different from 2 and 3, it divides n to exponent one. Its factor in the product is therefore p+1, so q also divides n. Its exponent in n is one. In particular q cannot divide either 1+3ᵉ or 1+2ᵃ, where a is the exponent of 2. Two distinct factors divisible by q would give q² dividing 2n.

## Reproduce the numerical checks

Run from the directory containing these files, using a C++ compiler and GMP.

```sh
g++ -O3 -std=c++17 PellCertificate.cpp -lgmpxx -lgmp -o pell_check
./pell_check 1000000
python3 verify_pell.py 1000
./pell_check 1000
python3 verify_pell.py 1000000 simple
```

The two 1000 runs give identical traces and gcd 1. The Python implementation multiplies pairs of coefficients in the quadratic ring directly. Its final command is a separate million-threshold check for the unitary-perfect case. It uses smaller exponents because every prime greater than 3 divides p+1 at most once in that case. Its trace is therefore different and its gcd is again 1. The full C++ calculation covers C unconditionally.

## Lean environment

The source uses Lean 4.33.1 and the Mathlib revision pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The merged R1 reduction at upstream open-math-agents commit `c0f4b81` proves the unitary balance equation in `prod_eq_two_mul`.

`Pell.lean` proves the general certificate implication and verifies binary powering in the quadratic ring. `Cofactor764.lean` and `Prime764.lean` also prove that every prime p dividing C is 1 modulo 1528 and that p+1 = 2·3ʲ·d implies d > 100,000. `Transport.lean` carries a witness from the cofactor to n. The million-threshold calculation is external exact integer arithmetic.

This is a research contribution for the two exponent-764 leaves. The project's full finiteness statement is still open.

The chain extends to a third prime r > 13 dividing q+1 and n. The exhaustive certificate checked 7,251,591 possibilities. See [third-prime.md](third-prime.md) and [third13.log](third13.log). The cofactor-only threshold 101 is also verified directly by the Lean kernel in Result764.lean.
