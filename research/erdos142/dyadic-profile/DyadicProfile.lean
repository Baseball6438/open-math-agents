import Std

/-!
Finite dyadic interpolation for a natural-valued subadditive function.
The statements use only natural numbers, so all discrepancy inequalities
are written with their denominators cleared. The analytical estimate from
the accompanying paper uses these inequalities and a geometric series.
-/

namespace DyadicProfile

def deficitSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => deficitSum f j + (2 * f (2 ^ j) - f (2 ^ (j + 1)))

private theorem extendToDouble (f : Nat → Nat)
    (subadd : ∀ x y, f (x + y) ≤ f x + f y) (H S : Nat)
    (bound : ∀ m ≤ H, H * f m ≤ m * f H + H * S)
    (m : Nat) (hm : m ≤ 2 * H) :
    H * f m ≤ m * f H + H * S := by
  by_cases small : m ≤ H
  · exact bound m small
  · let t := m - H
    have ht : t ≤ H := by dsimp [t]; omega
    have split : m = H + t := by dsimp [t]; omega
    calc
      H * f m ≤ H * (f H + f t) := by
        apply Nat.mul_le_mul_left
        rw [split]
        exact subadd H t
      _ = H * f H + H * f t := Nat.mul_add ..
      _ ≤ H * f H + (t * f H + H * S) := Nat.add_le_add_left (bound t ht) _
      _ = m * f H + H * S := by rw [split, Nat.add_mul, Nat.add_assoc]

theorem upper (f : Nat → Nat) (zero : f 0 = 0)
    (subadd : ∀ x y, f (x + y) ≤ f x + f y)
    (j m : Nat) (hm : m ≤ 2 ^ j) :
    2 ^ j * f m ≤ m * f (2 ^ j) + 2 ^ j * deficitSum f j := by
  induction j generalizing m with
  | zero =>
    have cases : m = 0 ∨ m = 1 := by
      simp at hm
      omega
    rcases cases with rfl | rfl <;> simp [deficitSum, zero]
  | succ j ih =>
    let H := 2 ^ j
    let U := f H
    let V := f (2 * H)
    let S := deficitSum f j
    let d := 2 * U - V
    have hpow : 2 ^ (j + 1) = 2 * H := by simp [H, Nat.pow_succ, Nat.mul_comm]
    have hm' : m ≤ 2 * H := hpow ▸ hm
    have hS : deficitSum f (j + 1) = S + d := by simp [deficitSum, S, d, V, H, U, hpow]
    have hV : V ≤ 2 * U := by
      have h := subadd H H
      simpa [V, U, Nat.two_mul] using h
    have hsum : 2 * U = V + d := by dsimp [d]; omega
    have hOld : H * f m ≤ m * U + H * S :=
      extendToDouble f subadd H S (fun n hn => ih n hn) m hm'
    have hd : m * d ≤ (2 * H) * d := Nat.mul_le_mul_right d hm'
    rw [hpow, hS]
    change (2 * H) * f m ≤ m * V + (2 * H) * (S + d)
    calc
      (2 * H) * f m = 2 * (H * f m) := Nat.mul_assoc ..
      _ ≤ 2 * (m * U + H * S) := Nat.mul_le_mul_left 2 hOld
      _ = m * (2 * U) + (2 * H) * S := by
        simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
      _ = (m * V + (2 * H) * S) + m * d := by
        rw [hsum, Nat.mul_add]; omega
      _ ≤ (m * V + (2 * H) * S) + (2 * H) * d := Nat.add_le_add_left hd _
      _ = m * V + (2 * H) * (S + d) := by rw [Nat.mul_add, Nat.add_assoc]

theorem lower (f : Nat → Nat) (zero : f 0 = 0)
    (subadd : ∀ x y, f (x + y) ≤ f x + f y)
    (j m : Nat) (hm : m ≤ 2 ^ j) :
    m * f (2 ^ j) ≤ 2 ^ j * f m + 2 ^ j * deficitSum f j := by
  let N := 2 ^ j
  let t := N - m
  have ht : t ≤ N := Nat.sub_le ..
  have split : m + t = N := by dsimp [t, N]; omega
  have hsum : f N ≤ f m + f t := by simpa only [split] using subadd m t
  have hmul := Nat.mul_le_mul_left N hsum
  rw [Nat.mul_add] at hmul
  have htotal : m * f N + t * f N = N * f N := by rw [← Nat.add_mul, split]
  have hbound : N * f t ≤ t * f N + N * deficitSum f j := upper f zero subadd j t ht
  change m * f N ≤ N * f m + N * deficitSum f j
  omega

/-- A positive-step arithmetic progression of length k in A. -/
def HasProgression (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i < k, A (a + i * d)

/-- Two copies separated by an empty block preserve progression-freeness. -/
theorem separatedCopies {A : Nat → Prop} {H k : Nat}
    (within : ∀ x, A x → 1 ≤ x ∧ x ≤ H)
    (hk : 3 ≤ k) (free : ¬ HasProgression A k) :
    ¬ HasProgression (fun x => A x ∨ ∃ y, A y ∧ x = 2 * H + y) k := by
  rintro ⟨a, d, hd, terms⟩
  have bounds (i : Nat) (hi : i < k) :
      (1 ≤ a + i * d ∧ a + i * d ≤ H) ∨
      (2 * H < a + i * d ∧ a + i * d ≤ 3 * H) := by
    rcases terms i hi with h | ⟨y, hy, heq⟩
    · exact Or.inl (within _ h)
    · have := within y hy
      right; omega
  have first := bounds 0 (by omega)
  have second := bounds 1 (by omega)
  have third := bounds 2 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at first second
  have step : d < H := by omega
  have starts := terms 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at starts
  apply free
  rcases starts with leftStart | ⟨y, rightStart, eqStart⟩
  · have inLeft (i : Nat) (hi : i < k) : a + i * d ≤ H := by
      induction i with
      | zero => simpa using (within a leftStart).2
      | succ i ih =>
        have prev := ih (by omega)
        have next := bounds (i+1) hi
        rw [Nat.succ_mul] at next ⊢
        omega
    refine ⟨a, d, hd, ?_⟩
    intro i hi
    rcases terms i hi with h | ⟨y, hy, heq⟩
    · exact h
    · have := within y hy
      have := inLeft i hi
      omega
  · refine ⟨y, d, hd, ?_⟩
    intro i hi
    rcases terms i hi with h | ⟨z, hz, heq⟩
    · have := within _ h
      have := within y rightStart
      omega
    · have : z = y + i * d := by omega
      simpa only [← this] using hz

/-- In base 2H, low digits from [0,H) cannot carry across a midpoint
equation. Thus both digit coordinates preserve three-term progressions. -/
theorem digitMidpoint {H x y z b c d : Nat}
    (hx : x < H) (hy : y < H) (hz : z < H)
    (prog : (x + (2*H)*b) + (z + (2*H)*d) = 2*(y + (2*H)*c)) :
    b + d = 2*c ∧ x + z = 2*y := by
  have pos : 0 < 2*H := by omega
  have lo : x + z < 2*H := by omega
  have mid : 2*y < 2*H := by omega
  have regroup : (x + z) + (2*H)*(b+d) = 2*y + (2*H)*(2*c) := by
    calc
      (x + z) + (2*H)*(b+d) = (x + (2*H)*b) + (z + (2*H)*d) := by
        rw [Nat.mul_add]; omega
      _ = 2*(y + (2*H)*c) := prog
      _ = 2*y + (2*H)*(2*c) := by
        simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]
  have quot := congrArg (fun t => t / (2*H)) regroup
  simp only [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lo,
    Nat.div_eq_of_lt mid, Nat.zero_add] at quot
  refine ⟨quot, ?_⟩
  rw [quot] at regroup
  omega

private theorem countUpper {P N m l T U V : Nat} (hm : m ≤ N)
    (prefixBound : P*l ≤ m*U + V) (total : N*U ≤ P*T + V) :
    (P*N)*l ≤ (P*m)*T + 2*(N*V) := by
  have hV := Nat.mul_le_mul_right V hm
  calc
    (P*N)*l = N*(P*l) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ N*(m*U + V) := Nat.mul_le_mul_left N prefixBound
    _ = m*(N*U) + N*V := by rw [Nat.mul_add, Nat.mul_left_comm N m U]
    _ ≤ m*(P*T + V) + N*V := Nat.add_le_add_right (Nat.mul_le_mul_left m total) _
    _ = (P*m)*T + m*V + N*V := by
      simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ (P*m)*T + 2*(N*V) := by omega

/-- Transfer a common linear bound for a prefix and its complementary
suffix to a two-sided error for their counts within an extremizer. Here
P is the scaling denominator and V the numerator of the allowed error. -/
theorem prefixCount {P N m l s T U V : Nat} (hm : m ≤ N) (size : l+s=T)
    (prefixBound : P*l ≤ m*U + V) (suffixBound : P*s ≤ (N-m)*U + V)
    (total : N*U ≤ P*T + V) :
    (P*N)*l ≤ (P*m)*T + 2*(N*V) ∧
    (P*m)*T ≤ (P*N)*l + 2*(N*V) := by
  refine ⟨countUpper hm prefixBound total, ?_⟩
  have hs := countUpper (Nat.sub_le N m) suffixBound total
  have partition : m+(N-m)=N := by omega
  have lengths : (P*m)*T + (P*(N-m))*T = (P*N)*T := by
    rw [← Nat.add_mul, ← Nat.mul_add, partition]
  have counts : (P*N)*l + (P*N)*s = (P*N)*T := by rw [← Nat.mul_add, size]
  omega

end DyadicProfile
