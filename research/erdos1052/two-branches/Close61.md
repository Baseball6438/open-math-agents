# Exclusion of the configuration containing 31 → 61

There is no new unitary perfect number in the two-exception configuration with the three fixed paths [3,11,43], [7,13,25], [31,61]. Within the subclass with at most two exceptional components this leaves only the configuration with 3 → 5 → 19 → 607, 7 → 223 and 31 → 3967. By Fermat19.md any new member must therefore have 16384 dividing its exponent of 2. In particular it has at least 9865 decimal digits: both 2^a and 2^a+1 divide it, so it exceeds 2^32768 > 10^9864.

This is a computer-assisted exclusion of one configuration. The remaining configuration and the uniform bound in R3.H2 are open. The argument has not been checked in Lean.

## Input results

Put a = v2(n), m = a/2, S = 2^a+1. As in Seed61.md and Rough61.md, d ≤ e are the two missing odd predecessors, one in each nonzero class modulo 3. Both are at least 13, neither is an existing full component, and neither shares a prime with an interior component. We use d ≤ D = 524291, e ≤ E = 2^36+1 < D², 5 exactly dividing de, and 25 terminal. Every prime of m is at least 1523 and is 1 or 3 modulo 8, and a ≥ 3046.

For each p | de the forced terminal full component is p^B with B = v_p(de) + v_p(S). A prime common to S and de other than 5 must be 1 modulo 12. Indeed all prime factors of S have 2-order with exact 2-part 4. An odd prime 2 modulo 3 occurring in S/5 has even valuation there; none below or equal to D divides S, by Seed61. If such a prime above D divided de, it would have valuation one in e and zero in d. Its full exponent would be odd, impossible since the additional full components are all 1 modulo 3. For p = 1 modulo 12 to divide S, the order of 2 modulo p must be 4s with s | m.

## Initial cover and predecessor traces

For 3 ≤ b ≤ 36 consider 2^b ≤ e ≤ 2^(b+1)+1, capped at E. Delete the e-path. Its abundance multiplier is at most e/(e−1). Thus the remaining odd abundance lies below 2 and its log is within 2/2^b of log 2, using a ≥ 3046. The integer event enumerator of note #687161 covers each d in this band, with 25 closed. Taking the largest upper bound returned for each d leaves 114865 preliminary values. Here and below a bound obtained in a band is only used after all relevant bands have been included.

Tracing a mandatory full power backwards visits successive odd parts of x+1. At each proper predecessor the code records admissible missing registers before asking whether that predecessor could be another full component. A trace may also return to 1 or attach to a compatible fixed component; the caller explicitly handles this outcome. The tests of full powers, coprimality and abundance are necessary conditions.

First suppose some p ≠ 5 divides both d and S. Ignore order-compatible primes of d temporarily; for every other non-5 prime p dividing d try every t = v_p(e) with p^t at most the band bound. The sink p^(v_p(d)+t) must either encounter e, encounter d, or attach without either missing predecessor. The first case specifies e. In the others retain p^t as a required divisor of e. Multiply the allowed powers for different primes, also requiring 5 | e when 5 does not divide d. Exact candidate pairs are tested directly.

For the 305 smaller-register cases left open by this procedure, tighten the bound on e by deleting its path and then trace a prime actually common to S and d. Its exponent B is at least two and can initially be arbitrarily large. The bounded-stop argument of Fermat19.md applies with the current fixed components and the new cap. If B has an odd prime factor, (p^B+1)/2 has at least two distinct prime divisors and must be missing, so p^B ≤ twice the cap. For B = 2^j the initial predecessors are 1+(p^B−1)/2^i for i < v2(p−1)+j. A small auxiliary prime with primitive root 2 and nondyadic order for p forces either a shared fixed factor or a repeated prime in a bounded number of these predecessors. For large j all possible earlier stops exceed the cap. The replay checks all remaining j by modular tests or exact paths. It asserts there is no unrestricted attachment or stop at d; any stop at e specifies the pair. This closes the common-prime case for d.

## Generating the larger register

Now all non-5 primes of d are absent from S. The same enumeration with their exact valuations leaves only 34 values of d permitting e beyond the explicitly recovered stops. For every retained product of shared powers the other nonseed prime powers dividing e are especially constrained. If p does not divide 5dS and p^z exactly divides e, the forced full sink p^z is at most e. Its backward path cannot stop at e, since a missing predecessor is strictly smaller than the full sink. Therefore p^z is reachable on an ordinary path or a path from d.

Enumerate a superset of these blocks forwards: start at 1, at 43 and 61 (the available fixed ends), or at d, and take children 2^j x−1 up to the bound. Include existing possible sink values 43 and 61. Additional powers are at least 1681 by the fixed abundance, and must pass the usual prime-power and coprimality tests. Multiplying pairwise coprime blocks enumerates all possible remaining factors if no extra common prime divides S and e. The verifier checks those pairs. Otherwise e has a prime p common to S, and must be a multiple of p times one of the shared-power products. For every open d other than 215, one deletion bounds this quotient by 13421773. All permitted prime multiples in that range are checked.

## The register 215

Here 43 and 25 are terminal and the one-deletion bound is H = 2^34+1. Write e = pz for a prime p common to e and S other than 5. If z still contains a seed prime, it can contain only one occurrence: p and every other non-5 seed prime exceed 6092, and 6093³ > H. All its other prime-power blocks are from the forward enumeration. In particular 5 and 43 do not divide e. This gives an explicit list of cofactor candidates up to H/6093. It includes z = 1 and permits e to be a square.

RegisterPrimes.cpp enumerates p = 12n+1 up to H by an ordinary segmented prime sieve. It removes the primes below 1523 from n to obtain g. The necessary condition is 4^g = −1 modulo p: if ord_p(2)=4s with s | m, then s divides n because s is coprime to 3, and g/s is odd. The sieve may keep additional primes. Its output covers all p in every preceding search as well.

For fast checking of e = pz, separate the e-path from the extensions of the fixed ordinary paths and the 215-path. Ignoring interactions between these two groups can only add candidates. With fixed abundance C, their two log additions, in scale W = 2^60, must sum to W log(2/C) up to the missing factor 1+2^(-a). The endpoint calculation uses alternating Taylor bounds of degrees 12 and 13 at 2/C−1, all evaluated as exact fractions.

Static215.cpp enumerates outward-rounded intervals for the contribution of the first group, by the event search of #687161. It carries the interval for each accumulated log sum and bounds the total remaining contribution on a track with first possible value x by 2W/(x−1), rounded up. Its upper allowance for all future ordinary births from exponent 53 onwards is 8W/2^53, rounded up. Every early exit caused by reaching a depth or size limit or sufficient precision records the full enclosing interval. Subtraction from the target gives allowed log contributions of the e-path. The two interval covers apply for e ≥ 2^24 and e ≥ 2^27. The latter uses the tighter deletion estimate. For smaller e all candidates are retained.

Path215.cpp then traces the single e-path, starting at 2e−1. At a proposal x, skipping replaces x by 2x+1; emitting it replaces x by 2x−1 and adds log(1+1/x). Both choices are tested whenever their outward interval can meet an allowed interval. In particular all uncertainty beyond the cutoff is retained. Fixed-point bounds use the alternating log series through its fourth term as in #687161. The two programs need no floating-point arithmetic. Finally each retained pair is tested by the forced predecessor paths and the full integer abundance frontier with a ≥ 3046. Every pair is excluded.

## Replay

From this directory run python3 Close61.py with assertions enabled, SymPy and a C++17 compiler. The runner builds the four enumerators in a temporary directory and regenerates all indices, primes and intervals from their input bounds. The earlier inputs can be replayed with Verify.py, Seed61.py and Rough61.py. Fermat19.py verifies the exponent restriction used only for the corollary about the sole remaining configuration.
