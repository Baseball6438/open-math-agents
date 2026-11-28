import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum

namespace Baseball6438.FourPrimes

def trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]

def passes (n : ℕ) : Bool :=
  trialPrimes.all (fun p => n == p || n % p != 0)

def cap (r : ℕ) : ℚ := ((r : ℚ)+1)/(r-1)
def factor (r : ℕ) : ℚ := ((r : ℚ)+1)/r

def weight (t : ℕ) : ℕ → ℕ → ℚ
  | 0, r =>
    if r=5 ∨ r=41 then factor r else
    if r=7 then (8/7)*(42/41) else cap r
  | d+1, r =>
    if r=5 ∨ r=41 then factor r else
    if r=7 then (8/7)*(42/41) else
    let options := (List.range 15).map fun i =>
      let p := (2*(i+1))*r-1
      if p ≠ 7 ∧ p ≠ 41 ∧ p ≠ t ∧ (p+1)%5 ≠ 0 ∧ (p+1)%7 ≠ 0 ∧
          (p+1)%41 ≠ 0 ∧ (p+1)%t ≠ 0 ∧ passes p then weight t d p else 1
    factor r * options.foldl max (cap (32*r-1))

def root (t i v : ℕ) : ℚ :=
  let r := 2^(i+1)*3^v-1
  if 5 ≤ r ∧ r ≠ t ∧ passes r then weight t 3 r else 1

def row (t i : ℕ) : ℚ := ((List.range 11).map (root t i)).prod

def fullBound (t : ℕ) : ℚ :=
  let box := ((List.range 16).map (row t)).prod
  box/(1 - (6/(2:ℚ)^16 + 2/(3:ℚ)^10))

end Baseball6438.FourPrimes
