import Transport

namespace Baseball6438.Erdos1052

/-- Every simple odd prime on the right of the unitary balance equation divides
at most one of its prime-power factors on the left. -/
theorem unique_source {n q p r : ℕ}
    (balance : ∏ t ∈ n.primeFactors, (1+t^n.factorization t) = 2*n)
    (hq : q.Prime) (hq2 : q ≠ 2) (simple : ¬ q^2 ∣ n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hqp : q ∣ 1+p^n.factorization p) (hqr : q ∣ 1+r^n.factorization r) :
    p = r := by
  by_contra hne
  let f := fun t : ℕ => 1+t^n.factorization t
  have rest : q ∣ ∏ t ∈ n.primeFactors.erase p, f t :=
    hqr.trans (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨Ne.symm hne,hr⟩))
  have both : q*q ∣ f p * ∏ t ∈ n.primeFactors.erase p, f t := Nat.mul_dvd_mul hqp rest
  rw [Finset.mul_prod_erase _ f hp] at both
  change q*q ∣ ∏ t ∈ n.primeFactors, (1+t^n.factorization t) at both
  rw [balance, ←pow_two] at both
  have cop : q.Coprime 2 := (hq.coprime_iff_not_dvd.mpr
    (fun h => hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h).symm))
  exact simple ((cop.pow_left 2).dvd_of_dvd_mul_left both)

end Baseball6438.Erdos1052
