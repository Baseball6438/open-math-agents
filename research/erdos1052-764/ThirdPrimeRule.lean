import WheelTransfer

namespace Baseball6438.Erdos1052
open Baseball6438.Pell

theorem excluded_order {p : ℕ} (hp : p.Prime) (hd : p ∣ cofactor)
    (hjac : jacobiSym 23 p = -1) (ks : List ℕ)
    (checked : Nat.gcd cofactor ((runPowers cofactor (24,5) ks).1+cofactor-1) = 1) :
    ¬ p+1 ∣ ks.prod := by
  rintro ⟨k,hk⟩
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · subst p
      exact False.elim ((show ¬ 2 ∣ cofactor by decide +kernel) hd)
    · exact h
  have hz := read_run hd (24,5) ks
  rw [hk,pow_mul,show readPair p (24,5) = (⟨24,5⟩ : A p) by rfl,
    frobenius_unit hp hodd hjac,one_pow] at hz
  let x := (runPowers cofactor (24,5) ks).1
  have hx : ((x : ℕ) : ZMod p) = 1 := congrArg QuadraticAlgebra.re hz
  have hc : ((cofactor : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hcast : ((1 : ℕ) : ZMod p) = ((x + cofactor : ℕ) : ZMod p) := by
    rw [Nat.cast_add, hx, hc, add_zero, Nat.cast_one]
  exact hp.not_dvd_one (checked ▸ Nat.dvd_gcd hd (((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast).dvd'))

set_option maxRecDepth 8192 in
theorem three_prime_rule {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ t ∈ n.primeFactors, (1+t^n.factorization t) = 2*n)
    (simple : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ p^2 ∣ n)
    (he : n.factorization 3 % 1528 = 764)
    (ks : List ℕ)
    (checked : Nat.gcd cofactor ((runPowers cofactor (24,5) ks).1+cofactor-1) = 1)
    (two : 2^(Nat.log 2 (cofactor+1)) ∣ ks.prod) (three : 3^(Nat.log 3 (cofactor+1)) ∣ ks.prod)
    (small : ∀ q, q.Prime → q ≤ 1000000 → q ∣ ks.prod)
    (terminal : ∀ q, q.Prime → 1000000 < q → q ≤ cofactor+1 →
      (∀ r, r.Prime → r ∣ q+1 → r ≤ 13) →
      (∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r^2 ∣ q+1) → q ∣ ks.prod) :
    ∃ p q r : ℕ, p.Prime ∧ p ∣ cofactor ∧ p ∣ n ∧ q.Prime ∧ q ∣ p+1 ∧ q ∣ n ∧
      1000000 < q ∧ r.Prime ∧ r ∣ q+1 ∧ r ∣ n ∧ 13 < r := by
  obtain ⟨p,hp,hd,hjac⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one cofactor_jacobi
  obtain ⟨hpn,hpval⟩ := cofactor_prime_in_n hn balance simple he hp hd
  have source {t : ℕ} (ht : t.Prime) (htn : t ∣ n) (hval : n.factorization t = 1) :
      t+1 ∣ 2*n := by
    rw [←balance]
    simpa [hval, Nat.add_comm] using
      Finset.dvd_prod_of_mem (fun s => 1+s^n.factorization s) (Nat.mem_primeFactors.mpr ⟨ht,htn,hn⟩)
  have inherit {t : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (htn : t ∣ 2*n) : t ∣ n :=
    (ht.dvd_mul.mp htn).resolve_left (fun h => ht2 ((Nat.prime_two.dvd_iff_eq ht.ne_one).mp h).symm)
  have no_square {t w : ℕ} (ht : t.Prime) (h2 : t ≠ 2) (h3 : t ≠ 3) (hw : w ∣ 2*n) :
      ¬ t^2 ∣ w := by
    intro h
    have cop : t.Coprime 2 := ht.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_two.dvd_iff_eq ht.ne_one).mp h).symm)
    exact simple t ht h2 h3 ((cop.pow_left 2).dvd_of_dvd_mul_left (h.trans hw))
  have hplus := source hp hpn hpval
  have ple := Nat.le_of_dvd (show 0 < cofactor by decide +kernel) hd
  by_contra hno
  apply excluded_order hp hd hjac ks checked
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hpow
  have size := (Nat.le_of_dvd (show 0 < p+1 by omega) hpow).trans (Nat.add_le_add_right ple 1)
  rcases eq_or_ne q 2 with rfl | h2
  · exact (pow_dvd_pow 2 (Nat.le_log_of_pow_le (by decide) size)).trans two
  rcases eq_or_ne q 3 with rfl | h3
  · exact (pow_dvd_pow 3 (Nat.le_log_of_pow_le (by decide) size)).trans three
  have hk : k < 2 := by
    by_contra! hk
    exact no_square hq h2 h3 hplus ((pow_dvd_pow q hk).trans hpow)
  interval_cases k
  · simp
  · simp only [pow_one] at hpow size ⊢
    rcases le_or_gt q 1000000 with hs | hs
    · exact small q hq hs
    have hqn := inherit hq h2 (hpow.trans hplus)
    have hval : n.factorization q = 1 := by
      have hpos := hq.factorization_pos_of_dvd hn hqn
      have hsq := simple q hq h2 h3
      rw [hq.pow_dvd_iff_le_factorization hn] at hsq
      omega
    have hqplus := source hq hqn hval
    apply terminal q hq hs size _ (fun r hr hr2 hr3 => no_square hr hr2 hr3 hqplus)
    intro r hr hrd
    by_contra! hbig
    exact hno ⟨p,q,r,hp,hd,hpn,hq,hpow,hqn,hs,hr,hrd,
      inherit hr (by omega) (hrd.trans hqplus),hbig⟩

end Baseball6438.Erdos1052
