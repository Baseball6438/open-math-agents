import OMAReductions.R_Erdos1052_erdos_1052_R1
import WheelFinal
import ForcedPrime

namespace Baseball6438.Erdos1052

/-- Exponent 764 modulo 1528 forces a simple prime above one million in a
second-generation factor, and identifies its unique source in the product. -/
theorem unitary_forced_child {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 % 1528 = 764) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ p ∣ n ∧ q.Prime ∧ q ∣ p+1 ∧ q ∣ n ∧
      1000000 < q ∧ (∀ r : ℕ, r.Prime → q ∣ 1+r^n.factorization r → r = p) ∧
      ¬ q ∣ 1+2^n.factorization 2 ∧ ¬ q ∣ 1+3^n.factorization 3 := by
  apply prime_and_unique_parent h.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h) _ he
    Wheel.wheel_gcd
  exact fun r hr hr2 hr3 hsq => hr3 ((unique r).mp ⟨hr,hr2,hsq⟩)

#print axioms unitary_forced_child

end Baseball6438.Erdos1052
