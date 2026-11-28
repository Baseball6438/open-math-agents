import Mathlib.Tactic.Ring

namespace Baseball6438.Pell

/-- The trace of the kth power, written using two conjugates of norm one. -/
def powerTrace {R : Type*} [CommRing R] (z w : R) (k : ℕ) : R := z^k+w^k

theorem trace_double {R : Type*} [CommRing R] (z w : R) (h : z*w=1) (k : ℕ) :
    powerTrace z w (2*k) = (powerTrace z w k)^2-2 := by
  have h1 : z^k*w^k = 1 := by rw [←mul_pow,h,one_pow]
  simp only [powerTrace, two_mul, pow_add]
  calc
    z^k*z^k+w^k*w^k = (z^k+w^k)^2-2*(z^k*w^k) := by ring
    _ = _ := by rw [h1]; ring

theorem trace_odd {R : Type*} [CommRing R] (z w : R) (h : z*w=1) (k : ℕ) :
    powerTrace z w (2*k+1) =
      powerTrace z w k * powerTrace z w (k+1) - (z+w) := by
  have h1 : z^k*w^k = 1 := by rw [←mul_pow,h,one_pow]
  simp only [powerTrace, two_mul, pow_succ, pow_add]
  calc
    z^k*z^k*z + w^k*w^k*w =
        (z^k+w^k)*(z^k*z+w^k*w) - (z+w)*(z^k*w^k) := by ring
    _ = _ := by rw [h1]; ring

theorem trace_compose {R : Type*} [CommRing R] (z w : R) (a b : ℕ) :
    powerTrace (z^a) (w^a) b = powerTrace z w (a*b) := by
  simp only [powerTrace,pow_mul]

end Baseball6438.Pell
