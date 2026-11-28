import WheelTransfer
import UniqueSource

namespace Baseball6438.Erdos1052
open Wheel

/-- A large prime in a successor has precisely one parent in the unitary sum. -/
theorem prime_and_unique_parent {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ t ∈ n.primeFactors, (1+t^n.factorization t) = 2*n)
    (simple : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ p^2 ∣ n)
    (he : n.factorization 3 % 1528 = 764)
    (checked : Nat.gcd cofactor ((stage 1001).1+cofactor-1) = 1) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ p ∣ n ∧ q.Prime ∧ q ∣ p+1 ∧ q ∣ n ∧
      1000000 < q ∧ (∀ r : ℕ, r.Prime → q ∣ 1+r^n.factorization r → r = p) ∧
      ¬ q ∣ 1+2^n.factorization 2 ∧ ¬ q ∣ 1+3^n.factorization 3 := by
  obtain ⟨p,q,hp,hpc,hpn,hq,hqp,hqn,hbig⟩ := unitary_million_of_gcd hn balance simple he checked
  have hpval := (cofactor_prime_in_n hn balance simple he hp hpc).2
  have h2 : q ≠ 2 := by omega
  have h3 : q ≠ 3 := by omega
  have hsrc (r : ℕ) (hr : r.Prime) (hd : q ∣ 1+r^n.factorization r) : r = p := by
    by_cases hrd : r ∣ n
    · exact unique_source balance hq h2 (simple q hq h2 h3)
        (Nat.mem_primeFactors.mpr ⟨hr,hrd,hn⟩) (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩) hd
        (by simpa [hpval, Nat.add_comm] using hqp)
    · rw [Nat.factorization_eq_zero_of_not_dvd hrd, pow_zero] at hd
      exact False.elim (h2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp hd).symm)
  refine ⟨p,q,hp,hpc,hpn,hq,hqp,hqn,hbig,hsrc,?_,?_⟩
  · intro h2src
    have hp2 := hsrc 2 Nat.prime_two h2src
    exact (show ¬ 2 ∣ cofactor by decide +kernel) (hp2.symm ▸ hpc)
  · intro h3src
    have hp3 := hsrc 3 Nat.prime_three h3src
    exact (show ¬ 3 ∣ cofactor by decide +kernel) (hp3.symm ▸ hpc)
end Baseball6438.Erdos1052
