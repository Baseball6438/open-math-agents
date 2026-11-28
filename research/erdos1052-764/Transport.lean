import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Cofactor764

namespace Baseball6438.Erdos1052

private theorem odd_source {n r p : ℕ} (hn : n ≠ 0)
    (balance : ∏ t ∈ n.primeFactors, (1+t^n.factorization t) = 2*n)
    (hr : r.Prime) (hrn : r ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpr : p ∣ 1+r^n.factorization r) : p ∣ n := by
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr,hrn,hn⟩
  have hdiv : (1+r^n.factorization r) ∣ 2*n := by
    rw [←balance]
    exact Finset.dvd_prod_of_mem _ hrmem
  exact (hp.dvd_mul.mp (hpr.trans hdiv)).resolve_left
    (fun h => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm)

theorem cofactor_prime_in_n {n p : ℕ} (hn : n ≠ 0)
    (balance : ∏ t ∈ n.primeFactors, (1+t^n.factorization t) = 2*n)
    (simple : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ p^2 ∣ n)
    (he : n.factorization 3 % 1528 = 764) (hp : p.Prime) (hpc : p ∣ cofactor) :
    p ∣ n ∧ n.factorization p = 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h : ¬ 2 ∣ cofactor := by decide +kernel
    exact h hpc
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h : ¬ 3 ∣ cofactor := by decide +kernel
    exact h hpc
  have expform : n.factorization 3 = 764 * (2 * (n.factorization 3 / 1528) + 1) := by omega
  have odd : Odd (2*(n.factorization 3/1528)+1) := ⟨_, rfl⟩
  have hc : cofactor ∣ 3^764+1 :=
    ⟨82, by decide +kernel⟩
  have hbase : 3^764+1 ∣ 1+3^(n.factorization 3) := by
    rw [expform, pow_mul, add_comm 1]
    simpa using (odd.nat_add_dvd_pow_add_pow (x := (3:ℕ)^764) (y := 1))
  have hn3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hpn := odd_source hn balance Nat.prime_three hn3 hp hp2 (hpc.trans (hc.trans hbase))
  have hfp : n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn hpn
    have hnot := simple p hp hp2 hp3
    rw [hp.pow_dvd_iff_le_factorization hn] at hnot
    omega
  exact ⟨hpn,hfp⟩

theorem transfer_large_child {n B : ℕ} (hn : n ≠ 0)
    (balance : ∏ t ∈ n.primeFactors, (1+t^n.factorization t) = 2*n)
    (simple : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ p^2 ∣ n)
    (he : n.factorization 3 % 1528 = 764) (hB : 3 ≤ B)
    (witness : ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ q.Prime ∧ q ∣ p+1 ∧ B < q) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ p ∣ n ∧ q.Prime ∧ q ∣ p+1 ∧ q ∣ n ∧ B < q := by
  obtain ⟨p,q,hp,hpc,hq,hqp,hgt⟩ := witness
  obtain ⟨hpn,hfp⟩ := cofactor_prime_in_n hn balance simple he hp hpc
  refine ⟨p,q,hp,hpc,hpn,hq,hqp,odd_source hn balance hp hpn hq (by omega) ?_,hgt⟩
  simpa [hfp, Nat.add_comm] using hqp

end Baseball6438.Erdos1052
