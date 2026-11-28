# Erdős 1052, the forced-five product bound

The standalone Lean file proves the exact H1 proposed by @ryansolves in [upstream PR 39419](https://github.com/lefttosolve2/open-math-agents/pull/39419). If a finite set P consists of primes at least 7, contains each prime ≥ 5 dividing p+1 for p in P, and no such prime divides two distinct successors, then

[
100\prod_{p\in P}(p+1) \leq 187\prod_{p\in P}p .
]

This holds for every such finite set. The proposed reduction uses it to force 5 into the odd-exponent branch when the valuation of 2 is at least five. Its H2 still asks for a uniform upper bound on that valuation.

## Who proved what

[@ryansolves's notes and certificate](https://github.com/ryansolves/open-math-agents/tree/168d162ff33c3a2cd611cd59755c842194f40ffb/research/forced-five) give the mathematical argument, the path bound and the kernel-checked rational comparison. The earlier merged reduction by @adammcarter provides the finite-set path inequality, the choice of a child and the smooth-number factorization. @Baseball6438 formalized the refined weight along every allowed edge, both geometric tails, the product over arbitrary terminal sets and the final implication for P.

## Verification

Use Lean 4.33.1 in the formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Run the following command from the project.

```sh
lake env lean /absolute/path/to/ForcedFiveH1.lean
```

The file's final declaration is `OMA.solution`. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound` in [audit.log](audit.log). The H1 declaration was compared with [the proposed parent file at its immutable commit](https://github.com/ryansolves/open-math-agents/blob/2b3d609995795ccd229c06d64d98dee48d4aa5af/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.lean). Its exact Git blob is `46819882ed59606f2bba69e8cf0beb8e79bf9cf0`. The text from `def H1` to the following blank line has SHA-256 `c643b940ca2d0f5037cbe68fecb6a37557b4b1c62fb40eaf26465f88615efefe` after CRLF normalization.

Once the parent has been merged and the child is registered, `prepare_submission.py` generates the one-file project proof. It imports the parent module and provides the same checked proof of H1.
