import BlockSieve
import Transport

namespace Baseball6438.Erdos1052.Wheel
open Baseball6438.Pell

theorem unitary_million_of_gcd {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ t ∈ n.primeFactors, (1+t^n.factorization t) = 2*n)
    (simple : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ p^2 ∣ n)
    (he : n.factorization 3 % 1528 = 764)
    (checked : Nat.gcd cofactor ((stage 1001).1+cofactor-1) = 1) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ p ∣ n ∧ q.Prime ∧ q ∣ p+1 ∧ q ∣ n ∧ 1000000 < q := by
  apply transfer_large_child hn balance simple he (by decide)
  obtain ⟨p,hp,hd,hjac⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one cofactor_jacobi
  obtain ⟨hpn,hpval⟩ := cofactor_prime_in_n hn balance simple he hp hd
  have hplus : p+1 ∣ 2*n := by
    rw [←balance]
    simpa [hpval, Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩))
  have simple' (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) : ¬ q^2 ∣ p+1 := by
    intro h
    have cop : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h).symm)
    exact simple q hq h2 h3 ((cop.pow_left 2).dvd_of_dvd_mul_left (h.trans hplus))
  by_contra hno
  have smooth (q : ℕ) (hq : q.Prime) (hdq : q ∣ p+1) : q ≤ 1000000 := by
    by_contra! h
    exact hno ⟨p,q,hp,hd,hq,hdq,h⟩
  obtain ⟨k,hk⟩ := small_successor_dvd hp hd smooth simple'
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · subst p
      exact False.elim ((show ¬ 2 ∣ cofactor by decide +kernel) hd)
    · exact h
  have hz := value_at hd 1001
  rw [hk, pow_mul, frobenius_unit hp hodd hjac, one_pow] at hz
  let x := (stage 1001).1
  have hx : ((x : ℕ) : ZMod p) = 1 := congrArg QuadraticAlgebra.re hz
  have hc : ((cofactor : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hcast : ((1 : ℕ) : ZMod p) = ((x + cofactor : ℕ) : ZMod p) := by rw [Nat.cast_add, hx, hc, add_zero, Nat.cast_one]
  exact hp.not_dvd_one (checked ▸ Nat.dvd_gcd hd (((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast).dvd'))

end Baseball6438.Erdos1052.Wheel
