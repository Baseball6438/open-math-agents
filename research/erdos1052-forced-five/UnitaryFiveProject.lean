module

public import FormalConjectures.ErdosProblems.«1052»
public import UnitaryForcesFive

@[expose] public section

/-! # A factor of five when three is the only repeated odd prime -/

namespace Baseball6438.ForcedFive

theorem five_dvd_of_single_three {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (h : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) : 5 ∣ n :=
  unitary_forces_five hu h

#print axioms five_dvd_of_single_three

end Baseball6438.ForcedFive
