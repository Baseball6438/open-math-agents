import FormalConjectures.ErdosProblems.«1052»
import UnitaryDirect

namespace Baseball6438.Erdos1052

/-- Exponent 764 modulo 1528 forces a simple prime above one million in a
second-generation factor, and identifies its unique source in the product. -/
theorem upstream_unitary_from_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 % 1528 = 764) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ p ∣ n ∧ q.Prime ∧ q ∣ p+1 ∧ q ∣ n ∧
      1000000 < q ∧ (∀ r : ℕ, r.Prime → q ∣ 1+r^n.factorization r → r = p) ∧
      ¬ q ∣ 1+2^n.factorization 2 ∧ ¬ q ∣ 1+3^n.factorization 3 :=
  unitary_from_divisors h unique he

#print axioms upstream_unitary_from_divisors

end Baseball6438.Erdos1052
