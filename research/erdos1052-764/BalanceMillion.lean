import ForcedPrime
import WheelFinal

namespace Baseball6438.Erdos1052

theorem balance_forced_child {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ t ∈ n.primeFactors, (1+t^n.factorization t) = 2*n)
    (simple : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ p^2 ∣ n)
    (he : n.factorization 3 % 1528 = 764) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ p ∣ n ∧ q.Prime ∧ q ∣ p+1 ∧ q ∣ n ∧
      1000000 < q ∧ (∀ r : ℕ, r.Prime → q ∣ 1+r^n.factorization r → r = p) ∧
      ¬ q ∣ 1+2^n.factorization 2 ∧ ¬ q ∣ 1+3^n.factorization 3 :=
  prime_and_unique_parent hn balance simple he Wheel.wheel_gcd

#print axioms balance_forced_child
end Baseball6438.Erdos1052
