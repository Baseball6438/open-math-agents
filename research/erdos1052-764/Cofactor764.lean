import Std

namespace Baseball6438.Erdos1052

def cofactor : Nat := (3 ^ 764 + 1) / 82

private def row (limit j : Nat) : Bool :=
  let u := 3 ^ j
  let residue := 255 ^ j % 764
  (List.range (limit / 764 + 1)).all fun k =>
    let p := 2 * u * (residue + 764 * k) - 1
    (p ≤ 1) || (cofactor % p != 0)

private def certificate (limit : Nat) : Bool :=
  (List.range 765).all (row limit)

set_option maxRecDepth 8192 in
private theorem extract_bound {limit p j d : Nat}
    (checked : certificate limit = true) (hp : 1 < p) (divides : p ∣ cofactor)
    (congruence : p % 1528 = 1) (successor : p + 1 = 2 * 3 ^ j * d) :
    limit < d := by
  have hd : 0 < d := by
    cases d with
    | zero => simp at successor
    | succ d => omega
  have hj : j < 765 := by
    apply Classical.byContradiction
    intro h
    have hu := Nat.pow_le_pow_right (n := 3) (by decide) (show 765 ≤ j by omega)
    have hpC := Nat.le_of_dvd (show 0 < cofactor by decide +kernel) divides
    have hprod := Nat.mul_le_mul_left (2 * 3 ^ j) (show 1 ≤ d by omega)
    have hc : cofactor < 3 ^ 765 := by decide +kernel
    simp only [Nat.mul_one] at hprod
    omega
  apply Classical.byContradiction
  intro h
  have hdlim : d ≤ limit := by omega
  have ok := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  unfold row at ok
  have mod1 : (3 ^ j * d) % 764 = 1 := by
    rw [Nat.mul_assoc] at successor
    omega
  have inv : (255 ^ j * 3 ^ j) % 764 = 1 := by
    rw [← Nat.mul_pow, Nat.pow_mod]
    simp
  have hs : d % 764 = 255 ^ j % 764 := calc
    d % 764 = (255 ^ j * 3 ^ j * d) % 764 := by
      rw [Nat.mul_mod (255 ^ j * 3 ^ j) d, inv]
      simp
    _ = (255 ^ j * (3 ^ j * d)) % 764 := by rw [Nat.mul_assoc]
    _ = 255 ^ j % 764 := by
      rw [Nat.mul_mod (255 ^ j) (3 ^ j * d), mod1]
      simp
  have hdiv : d / 764 < limit / 764 + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right hdlim)
  have hdvd := List.all_eq_true.mp ok (d / 764) (List.mem_range.mpr hdiv)
  have hdrep : 255 ^ j % 764 + 764 * (d / 764) = d := by
    rw [← hs, Nat.mod_add_div]
  have hp' : 2 * 3 ^ j * d - 1 = p := by omega
  simp [hdrep, hp', Nat.mod_eq_zero_of_dvd divides, Nat.not_le_of_gt hp] at hdvd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked_100000 : certificate 100000 = true := by decide +kernel

theorem stripped_successor_gt_100000 {p j d : Nat}
    (hp : 1 < p) (divides : p ∣ cofactor) (congruence : p % 1528 = 1)
    (successor : p + 1 = 2 * 3 ^ j * d) : 100000 < d :=
  extract_bound checked_100000 hp divides congruence successor

end Baseball6438.Erdos1052
