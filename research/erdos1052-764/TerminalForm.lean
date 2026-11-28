import Pell
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace Baseball6438.Erdos1052

theorem terminal_form {q : ℕ} (hq : q.Prime) (hbig : 2 < q)
    (bound : ∀ r, r.Prime → r ∣ q+1 → r ≤ 13)
    (simple : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r^2 ∣ q+1) :
    ∃ i j d : ℕ, 0 < i ∧ d ∣ 5005 ∧ q+1 = 2^i*3^j*d := by
  let s := q+1
  have hs : s ≠ 0 := by dsimp [s]; omega
  let i := s.factorization 2
  let j := s.factorization 3
  let t := 2^i*3^j
  have hi : 0 < i := by
    apply Nat.prime_two.factorization_pos_of_dvd hs
    obtain h | h := hq.eq_two_or_odd
    · omega
    · apply Nat.dvd_of_mod_eq_zero
      dsimp [s]
      omega
  have hcop : (2^i).Coprime (3^j) :=
    ((show Nat.Coprime 2 3 by decide).pow_left i).pow_right j
  have ht : t ∣ s := hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd s 2) (Nat.ordProj_dvd s 3)
  have hbound : s ∣ t*5005 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r k hr hd
    rcases eq_or_ne r 2 with rfl | h2
    · have hk := (Nat.prime_two.pow_dvd_iff_le_factorization hs).mp hd
      exact (pow_dvd_pow 2 hk).trans ((dvd_mul_right (2^i) (3^j)).trans (dvd_mul_right t 5005))
    rcases eq_or_ne r 3 with rfl | h3
    · have hk := (Nat.prime_three.pow_dvd_iff_le_factorization hs).mp hd
      exact (pow_dvd_pow 3 hk).trans ((dvd_mul_left (3^j) (2^i)).trans (dvd_mul_right t 5005))
    have hk : k < 2 := by
      by_contra! hk
      exact simple r hr h2 h3 ((pow_dvd_pow r hk).trans hd)
    interval_cases k
    · simp
    · simp only [pow_one] at hd ⊢
      have hb := bound r hr hd
      have h5005 : r ∣ 5005 := by
        interval_cases r <;> norm_num at *
      exact h5005.trans (dvd_mul_left 5005 t)
  obtain ⟨d,hd⟩ := ht
  have htpos : 0 < t := by dsimp [t]; positivity
  refine ⟨i,j,d,hi,?_,hd⟩
  rw [hd] at hbound
  exact (Nat.mul_dvd_mul_iff_left htpos).mp hbound

end Baseball6438.Erdos1052
