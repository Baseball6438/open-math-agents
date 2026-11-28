import PortableBalance
import ForcedPrime
import WheelFinal

namespace Baseball6438.Erdos1052

theorem unitary_from_divisors {n : ℕ}
    (h : (∑ i ∈ (Finset.Ico 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), i) = n ∧ 0 < n)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 % 1528 = 764) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ p ∣ n ∧ q.Prime ∧ q ∣ p+1 ∧ q ∣ n ∧
      1000000 < q ∧ (∀ r : ℕ, r.Prime → q ∣ 1+r^n.factorization r → r = p) ∧
      ¬ q ∣ 1+2^n.factorization 2 ∧ ¬ q ∣ 1+3^n.factorization 3 := by
  have hu : Baseball6438.Portable.IsUnitaryPerfect n := h
  apply prime_and_unique_parent h.2.ne' (Baseball6438.Portable.prod_eq_two_mul hu) _ he Wheel.wheel_gcd
  exact fun r hr hr2 hr3 hsq => hr3 ((unique r).mp ⟨hr,hr2,hsq⟩)

#print axioms unitary_from_divisors
end Baseball6438.Erdos1052
