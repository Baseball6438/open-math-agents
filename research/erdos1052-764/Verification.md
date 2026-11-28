# Verification scope

The three statements below use different hypotheses.

| Statement | Verification |
| --- | --- |
| Some prime divisor p of C has a prime q > 1,000,000 in p+1. | Exact GMP trace and gcd, with a kernel-checked general implication in Pell.lean. |
| In the stipulated unitary-perfect case both p and q divide n, and p is the unique source of q in the divisor-sum product. | Unitary764.lean, using the accepted R1 balance formula and a separate certificate tailored to the simple odd primes of n. |
| The primes can be chosen with an additional prime r > 13 dividing q+1 and n. | Exact GMP enumeration and gcd in ThirdPrime.cpp, with its own inputs and trace. |

Here C = (3⁷⁶⁴ + 1)/82. The second and third statements assume that 3 is the only repeated odd prime of n and that its exponent is 764 modulo 1528.

## Million-threshold kernel certificate

Set W equal to the product of primes at most 1000. Starting with 24+5√23 modulo C, successively raise to 2¹²⁰⁸, 3⁷⁶⁵, W, and each nonnegative integer t < 1,001,000 coprime to W. Every prime q ≤ 1,000,000 divides the total exponent. Indeed q either divides W or occurs among the t. For p dividing C, the powers of 2 and 3 in p+1 are bounded by the first two powers in the list. In the stipulated unitary-perfect case every other prime has exponent at most one in p+1. Thus a p+1 with all primes ≤ 1,000,000 divides this total exponent.

The 41 WheelPart files prove 1001 modular transitions in the kernel. Each transition covers 1000 consecutive values of t. WheelFinal.lean composes them and checks the final gcd. The verification uses arithmetic on pairs of coefficients, and the gcd uses the real coefficient minus one. This gives the same obstruction as trace minus two because C is odd.

The checked sources contain every starting and ending residue. To regenerate the 41 files from integer arithmetic, run these commands in the certificate directory.

```sh
python3 make_checkpoints.py
python3 write_wheel_lean.py
```

## Build

Use Lean 4.33.1 and the pinned formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, which selects Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. In that project, create a directory named OMAReductions and copy the merged upstream file reductions/Erdos1052.erdos_1052.R1.lean into it as R_Erdos1052_erdos_1052_R1.lean. Register the OMAReductions library in lakefile.toml as specified below if it is not already configured.

```toml
[[lean_lib]]
name = "OMAReductions"
globs = ["OMAReductions.+"]
```

From the formal-conjectures project, first build the merged module, then run the check script with its absolute path.

```sh
lake exe cache get
lake build OMAReductions.R_Erdos1052_erdos_1052_R1
lake env bash /absolute/path/to/research/erdos1052-764/check.sh
```

Two project checks import the official unitary-perfect predicate directly. [Unitary764.lean](Unitary764.lean) also imports the unmodified merged R1 reduction. The audits are in [unitary-million.log](unitary-million.log) and [upstream-direct.log](upstream-direct.log). The kernel prints the axioms of the final theorem. The project uses propext, Classical.choice and Quot.sound. The 764 restriction does not supply a uniform upper bound on the exponent of 2.


A second entry point spells out the sum over proper unitary divisors in the theorem itself. It uses the same two pinned definitions and just the declarations needed from the accepted R1 balance proof. This route needs the Mathlib cache and the two source files, and compiles with smaller imports. The extractor checks the SHA-256 hashes of both sources before selecting the declarations. From the pinned formal-conjectures directory, run

```sh
lake env bash /absolute/path/to/research/erdos1052-764/check.sh \
    FormalConjectures/ErdosProblems/1052.lean \
    /absolute/path/to/open-math-agents/reductions/Erdos1052.erdos_1052.R1.lean
```

The axiom audits for the product-balance form and the explicit divisor-sum form are in [balance-million.log](balance-million.log) and [unitary-direct.log](unitary-direct.log).
