import Mathlib.FieldTheory.Finite.Basic
import Cofactor764

namespace Baseball6438.Erdos1052

private theorem three_pow_ne_one {p k : ℕ} (hp : p.Prime) (hd : p ∣ cofactor)
    (cop : Nat.gcd (3 ^ k - 1) cofactor = 1) : (3 : ZMod p) ^ k ≠ 1 := by
  intro he
  have hh : ((1 : ℕ) : ZMod p) = ((3 ^ k : ℕ) : ZMod p) := by simpa using he.symm
  have hh' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh).dvd'
  exact hp.not_dvd_one (cop ▸ Nat.dvd_gcd hh' hd)

set_option maxRecDepth 8192 in
theorem prime_factor_residue {p : ℕ} (hp : p.Prime) (hd : p ∣ cofactor) : p % 1528 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have z : (3 : ZMod p) ^ 1528 = 1 := by
    have h : 3 ^ 1528 ≡ 1 [MOD cofactor] := by decide +kernel
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd hd)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hh
  have ord : orderOf (3 : ZMod p) = 1528 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) z
    intro r hr hdiv
    have hfac : 1528 = 2 * (2 * (2 * 191)) := by decide
    rw [hfac] at hdiv
    rcases hr.dvd_mul.mp hdiv with h | h
    · have hh := (Nat.prime_two.dvd_iff_eq hr.ne_one).mp h
      subst r
      exact three_pow_ne_one hp hd (by decide +kernel)
    rcases hr.dvd_mul.mp h with h | h
    · have hh := (Nat.prime_two.dvd_iff_eq hr.ne_one).mp h
      subst r
      exact three_pow_ne_one hp hd (by decide +kernel)
    rcases hr.dvd_mul.mp h with h | h
    · have hh := (Nat.prime_two.dvd_iff_eq hr.ne_one).mp h
      subst r
      exact three_pow_ne_one hp hd (by decide +kernel)
    · have h191 : Nat.Prime 191 := by decide
      have hh := (h191.dvd_iff_eq hr.ne_one).mp h
      subst r
      exact three_pow_ne_one hp hd (by decide +kernel)
  have hn : (3 : ZMod p) ≠ 0 := fun h => by
    rw [h, zero_pow (by decide : 1528 ≠ 0)] at z
    exact zero_ne_one z
  have divis := ZMod.orderOf_dvd_card_sub_one hn
  rw [ord, Nat.dvd_iff_mod_eq_zero] at divis
  have := hp.two_le
  omega

theorem large_stripped_successor {p j d : ℕ} (hp : p.Prime) (hd : p ∣ cofactor)
    (succ : p + 1 = 2 * 3 ^ j * d) : 100000 < d :=
  stripped_successor_gt_100000 hp.one_lt hd (prime_factor_residue hp hd) succ

end Baseball6438.Erdos1052
