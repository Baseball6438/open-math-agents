# Odd-prime factors of `2^p + 1`

This is a Lean certificate for a structural fact used in the surviving odd-exponent branch of Erdős 1052.

If `p` and `r` are odd primes, `r ≠ 3`, and `r ∣ 2^p + 1`, then

```text
2p ∣ r - 1,
```

so in particular `r ≥ 2p + 1`. This strengthens the currently recorded lower bound `r ≥ p` for prime factors of the nontrivial quotient `(2^p + 1) / 3`.

The proof works in `ZMod r`. The element `-2` has `p`th power one. It is not one because that would force `r = 3`; hence its multiplicative order is exactly the prime `p`. The order divides `r - 1`. Since `r` is odd and `p` is odd, coprimality then gives `2p ∣ r - 1`.

Pinned Lean 4.33.1 checks [OddIndexFactor.lean](OddIndexFactor.lean). Its two exported theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
certdir=/absolute/path/to/research/erdos1052-odd-index-factor
lake env lean -R "$certdir" "$certdir/OddIndexFactor.lean"
```
