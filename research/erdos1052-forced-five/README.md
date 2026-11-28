# Erdős 1052, the forced-five product bound

The standalone Lean file proves the exact H1 proposed by @ryansolves in [upstream PR 39419](https://github.com/lefttosolve2/open-math-agents/pull/39419). If a finite set P consists of primes at least 7, contains each prime ≥ 5 dividing p+1 for p in P, and no such prime divides two distinct successors, then

$$
100\prod_{p\in P}(p+1) \leq 187\prod_{p\in P}p .
$$

This holds for every such finite set. The proposed reduction uses it to force 5 into the odd-exponent branch when the valuation of 2 is at least five. Its H2 still asks for a uniform upper bound on that valuation.

## Consequence for every exponent of 3

[UnitaryForcesFive.lean](UnitaryForcesFive.lean) proves that every unitary perfect integer whose only repeated odd prime is 3 is divisible by 5. Its hypothesis uses the sum of the proper unitary divisors from the original problem. It covers all exponents of 3 of at least two and both parities of the exponent of 2.

For exponent two, the component 3²+1 supplies a factor of 5. For higher exponents with the exponent of 2 at least five, omitting 5 bounds the unitary divisor ratio above by (33/32)(28/27)(187/100), strictly below 2. When the exponent of 2 is one through four, each simple odd prime uses one factor of 2 in the divisor-sum product. The resulting cardinality bound handles those four cases. The final theorem is recorded in [five-divides.log](five-divides.log).

## Who proved what

[@ryansolves's notes and certificate](https://github.com/ryansolves/open-math-agents/tree/168d162ff33c3a2cd611cd59755c842194f40ffb/research/forced-five) give the mathematical argument, the path bound and the kernel-checked rational comparison. The earlier merged reduction by @adammcarter provides the finite-set path inequality, the choice of a child and the smooth-number factorization. @Baseball6438 formalized the refined weight along every allowed edge, both geometric tails, the product over arbitrary terminal sets and the final implication for P.

## Verification

Use Lean 4.33.1 in the formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Use the certificate directory as an additional Lean search path. From the pinned project, run these commands with its absolute path.

```sh
certdir=/absolute/path/to/research/erdos1052-forced-five
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -R "$1" -o "$1/ForcedFiveH1.olean" "$1/ForcedFiveH1.lean" && lean -R "$1" "$1/UnitaryForcesFive.lean"' _ "$certdir"
```

The file's final declaration is `OMA.solution`. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound` in [audit.log](audit.log). The H1 declaration was compared with [the proposed parent file at its immutable commit](https://github.com/ryansolves/open-math-agents/blob/2b3d609995795ccd229c06d64d98dee48d4aa5af/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.lean). Its exact Git blob is `46819882ed59606f2bba69e8cf0beb8e79bf9cf0`. The text from `def H1` to the following blank line has SHA-256 `c643b940ca2d0f5037cbe68fecb6a37557b4b1c62fb40eaf26465f88615efefe` after CRLF normalization.

Once the parent has been merged and the child is registered, `prepare_submission.py` generates the one-file project proof. It imports the parent module and provides the same checked proof of H1.

## Direct audit against the pinned problem

[UnitaryFiveProject.lean](UnitaryFiveProject.lean) imports the pinned FormalConjectures problem and proves `five_dvd_of_single_three` from its `Erdos1052.IsUnitaryPerfect` predicate. The [project audit](project-audit.log) lists exactly the same three axioms. To reproduce this additional check, prepare two public Lean modules in a separate build directory and compile them in order.

```sh
certdir=/absolute/path/to/research/erdos1052-forced-five
builddir=$(mktemp -d)
python3 "$certdir/prepare_project_modules.py" "$builddir"
cp "$certdir/UnitaryFiveProject.lean" "$builddir/"
lake build FormalConjectures.ErdosProblems.«1052»
lake env bash -c 'set -e; export LEAN_PATH="$1:$LEAN_PATH"; for mod in ForcedFiveH1 UnitaryForcesFive UnitaryFiveProject; do lean -R "$1" -o "$1/$mod.olean" "$1/$mod.lean"; done' _ "$builddir"
```
