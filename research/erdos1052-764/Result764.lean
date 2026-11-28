import Pell
import Cofactor764

namespace Baseball6438.Erdos1052
open Baseball6438.Pell

set_option maxRecDepth 8192 in
theorem cofactor_jacobi : jacobiSym 23 cofactor = -1 := by
  have ho : Odd cofactor := Nat.odd_iff.mpr (by decide +kernel)
  change jacobiSym ((23 : ℕ) : ℤ) cofactor = -1
  rw [jacobiSym.mod_right' 23 ho, show cofactor % (4 * 23) = 17 by decide +kernel]
  norm_num

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cutoff_101 : ∃ p q : ℕ, p.Prime ∧ p ∣ cofactor ∧ q.Prime ∧ q ∣ p+1 ∧ 101 < q := by
  apply large_child_of_certificate (by decide +kernel) cofactor_jacobi
  unfold certificate
  decide +kernel
end Baseball6438.Erdos1052
