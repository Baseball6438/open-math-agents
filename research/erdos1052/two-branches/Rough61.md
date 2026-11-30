# Small prime divisors of the exponent in the 31 → 61 configuration

Let n be a hypothetical new unitary perfect number in the configuration [3,11,43], [7,13,25], [31,61] with at most two exceptional components. Write a for the exact exponent of 2 in n and m = a/2. Every prime divisor of m is at least 1523. Thus a ≥ 3046 and n has at least 1834 decimal digits. The exclusion holds for multiples of each forbidden prime regardless of the sizes of m and n.

The hypotheses and the previous computer-assisted results are recorded in Seed61.md in this directory. In particular m ≥ 101 is odd, all its prime divisors are 1 or 3 modulo 8, 3 does not divide m, and for every u dividing m all primes 2 modulo 3 have even exponent in (4^u+1)/5. The missing odd registers satisfy d ≤ 524291 and e ≤ 2^36+1, and 5 divides de exactly once.

Consider the 114 primes r between 7 and 1499 congruent to 1 or 3 modulo 8. For 106 of them Rough61.json supplies a divisor w of (4^r+1)/5 that is 2 modulo 3 and coprime to its complementary factor. Unique factorization forces a prime 2 modulo 3 to odd exponent in the quotient. Thus r cannot divide m. These certificates only require integer division and gcd. The Cunningham Project Table 2LM was used to discover the divisors. The replay verifies every integer independently.

For the eight remaining primes the following table gives a prime p congruent to 13 modulo 24 that divides 4^r+1 exactly once.

| r | p |
|---|---|
| 11 | 397 |
| 19 | 229 |
| 89 | 1069 |
| 113 | 58309 |
| 137 | 206875670104957744917147613 |
| 283 | 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 |
| 379 | 4549 |
| 443 | 773339215189 |

Assume r divides m. Since p is 5 modulo 8, p cannot divide m. Lifting the exponent in (4^r)^(m/r)+1 shows that the exponent of p in 2^a+1 is exactly one. The sink product identity now forces a terminal full component p^(1+t), where t is the exponent of p in de. For these split primes all nonnegative t must be tested, including zero. With d and e bounded by E = 2^36+1, only t with p^ceil(t/2) ≤ E are possible. The predecessor of each full power x equals the odd part of x+1. Trace that chain backwards, branching at each possible missing register and checking any attachment to an existing component or a root. At a register h, the other register's exact p-valuation is t minus the valuation of h. All remaining tests are the same necessary conditions and integer abundance bounds of Seed61.py, with 25 terminal. Each of the eight searches exhausts all possible configurations. No unrestricted attachment survives. RoughCert.json contains recursive Pocklington certificates for all eight primes.

The smallest prime at least 1500 in either allowed residue class is 1523. Finally 2^a+1 divides the odd part of n, because it is an odd factor of the sum of unitary divisors, which is 2n. Therefore n ≥ 2^a(2^a+1) > 2^6092 > 10^1833. This concerns a single configuration. Its existence and the uniform bound R3.H2 remain open.

Run python3 Rough61.py with SymPy and assertions enabled. To replay the earlier inputs, run Verify.py and Seed61.py as documented in this directory. The terminal enumerator retains its earlier default for inert primes. Only its new split-prime mode tests valuations of both parities. These are computer-assisted arguments and have not been checked in Lean.

Reference for factor discovery: https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
