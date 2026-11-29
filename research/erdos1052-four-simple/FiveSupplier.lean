import Std

namespace FourSimple

/-- Once the size bound on a component supplying 5 is known, its exponent is two. -/
theorem five_supplier_square {p e : Nat}
    (hp : 11 ≤ p) (hpOdd : p % 2 = 1) (hp3 : p % 3 ≠ 0) (hp7 : p % 7 ≠ 0)
    (he : 2 ≤ e) (hsize : p ^ e < 250000)
    (h5 : (p ^ e + 1) % 5 = 0) (h3 : (p ^ e + 1) % 3 ≠ 0)
    (h7 : (p ^ e + 1) % 7 ≠ 0) : e = 2 := by
  by_cases h : e = 2
  · exact h
  exfalso
  have h3e : 3 ≤ e := by omega
  have ppos : 0 < p := by omega
  have hp63 : p < 63 := by
    apply Nat.lt_of_not_ge
    intro hsmall
    have hle : 63 ^ 3 ≤ p ^ e :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega : 63 ≤ p) 3)
        (Nat.pow_le_pow_right ppos h3e)
    omega
  have he6 : e < 6 := by
    apply Nat.lt_of_not_ge
    intro hsmall
    have hle : 11 ^ 6 ≤ p ^ e :=
      Nat.le_trans (Nat.pow_le_pow_left hp 6)
        (Nat.pow_le_pow_right ppos (by omega : 6 ≤ e))
    omega
  let fails (r k : Nat) : Bool :=
    decide (11 ≤ r ∧ r % 2 = 1 ∧ r % 3 ≠ 0 ∧ r % 7 ≠ 0 ∧ 3 ≤ k ∧ r ^ k < 250000 ∧
      (r ^ k + 1) % 5 = 0 ∧ (r ^ k + 1) % 3 ≠ 0 ∧ (r ^ k + 1) % 7 ≠ 0)
  have checked : (List.range 63).all (fun r => (List.range 6).all (fun k => !(fails r k))) = true :=
    by decide +kernel
  have row := List.all_eq_true.mp checked p (List.mem_range.mpr hp63)
  have cell := List.all_eq_true.mp row e (List.mem_range.mpr he6)
  have hit : fails p e = true := by
    exact decide_eq_true ⟨hp, hpOdd, hp3, hp7, h3e, hsize, h5, h3, h7⟩
  simp [hit] at cell

end FourSimple
