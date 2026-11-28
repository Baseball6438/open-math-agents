import Mathlib.NumberTheory.Fermat

/-!
Prime divisors of the nontrivial part of `2^p + 1` for an odd prime index.
-/

namespace Baseball6438.OddIndexFactor

theorem two_mul_prime_dvd_sub_one_of_dvd_two_pow_add_one
    {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hdiv : r ∣ 2 ^ p + 1) :
    2 * p ∣ r - 1 := by
  letI : Fact r.Prime := ⟨hr⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hpow : (2 : ZMod r) ^ p = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ p + 1) r).mpr hdiv
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hnegpow : (-2 : ZMod r) ^ p = 1 := by
    rw [hpodd.neg_pow, hpow, neg_neg]
  have hnegne : (-2 : ZMod r) ≠ 1 := by
    intro h
    have hthree : (3 : ZMod r) = 0 := by
      calc
        (3 : ZMod r) = -(-2 : ZMod r) + 1 := by ring
        _ = -1 + 1 := by rw [h]
        _ = 0 := by ring
    have : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp hthree
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp this)
  have hord : orderOf (-2 : ZMod r) = p := orderOf_eq_prime hnegpow hnegne
  have hpdvd : p ∣ r - 1 := by
    simpa [hord] using (ZMod.orderOf_dvd_card_sub_one (a := (-2 : ZMod r)) (by
      intro hzero
      have htwo : (2 : ZMod r) = 0 := by
        calc
          (2 : ZMod r) = -(-2 : ZMod r) := by ring
          _ = -0 := by rw [hzero]
          _ = 0 := by ring
      have hrdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp htwo
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hrdvd)))
  have h2dvd : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
    use k
    omega
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr hpodd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd h2dvd hpdvd

theorem two_mul_prime_add_one_le_of_dvd_two_pow_add_one
    {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hdiv : r ∣ 2 ^ p + 1) :
    2 * p + 1 ≤ r := by
  have hd := two_mul_prime_dvd_sub_one_of_dvd_two_pow_add_one
    hp hp2 hr hr2 hr3 hdiv
  have hpos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
  have hle : 2 * p ≤ r - 1 := Nat.le_of_dvd hpos hd
  omega

end Baseball6438.OddIndexFactor
