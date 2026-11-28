import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

-- Complete kernel proof of H1 proposed in upstream PR #39419.
-- The path method, numeric certificate and proposed statement are @ryansolves's.
-- The finite-set path lemma and prime-factor decomposition are by @adammcarter.
-- @Baseball6438 supplies the chain-weight inequalities, geometric tail, root-product
-- bound, and their assembly into the stated finite-prime-set theorem.
-- uses note #190885
-- uses note #191056

-- Certificate and path induction by @ryansolves, from commit 168d162ff33c3a2cd611cd59755c842194f40ffb.

namespace SingleThreeCore

def pathOK (r : ℕ) : List ℕ → Prop
  | [] => True
  | s :: rest => 2*r ≤ s+1 ∧ pathOK s rest

def pathProduct (r : ℕ) (rest : List ℕ) : ℚ :=
  ((r : ℚ)+1)/r * (rest.map (fun s : ℕ => ((s : ℚ)+1)/s)).prod

theorem path_cap {r : ℕ} {rest : List ℕ} (hr : 2 ≤ r) (h : pathOK r rest) :
    pathProduct r rest ≤ ((r : ℚ)+1)/(r-1) := by
  induction rest generalizing r with
  | nil =>
    simp only [pathProduct, List.map_nil, List.prod_nil, mul_one]
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  | cons s tail ih =>
    obtain ⟨hs, htail⟩ := h
    have hs2 : 2 ≤ s := by omega
    have hrest := ih hs2 htail
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hs' : (2:ℚ) ≤ s := by exact_mod_cast hs2
    have hg : (2:ℚ)*r ≤ s+1 := by exact_mod_cast hs
    have hrat : ((s:ℚ)+1)/(s-1) ≤ (r:ℚ)/(r-1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    calc pathProduct r (s::tail) = ((r:ℚ)+1)/r * pathProduct s tail := by
          simp [pathProduct, mul_assoc]
         _ ≤ ((r:ℚ)+1)/r * ((r:ℚ)/(r-1)) :=
          mul_le_mul_of_nonneg_left (hrest.trans hrat) (by positivity)
         _ = _ := by field_simp

def trial (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].all (fun p => n == p || n % p != 0)

def chainBound : ℕ → ℕ → ℚ
  | 0,r => ((r:ℚ)+1)/(r-1)
  | depth+1,r =>
    let options := [2,4,6,8,12].map fun k : ℕ =>
      if trial (k*r-1) then chainBound depth (k*r-1) else 1
    ((r:ℚ)+1)/r * options.foldl max ((14*r:ℚ)/(14*r-2))

def rootBound (u v : ℕ) : ℚ :=
  let r := 2^u*3^v-1
  if 7 ≤ r ∧ trial r then chainBound 3 r else 1

def smallProduct : ℚ :=
  ((List.range 16).map fun i => ((List.range 11).map (rootBound (i+1))).prod).prod

def tailSum : ℚ := 6/(2^16) + 2/(3^10)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem certificate : smallProduct/(1-tailSum) < 187/100 := by decide +kernel

end SingleThreeCore

-- These four declarations are taken from the project's merged reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean. Their proofs are unchanged.
namespace Baseball6438.ForcedFive.Upstream

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩


theorem two_pow_mul_pow_of_odd_primes_eq {M z : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = z) : ∃ k j, M = 2 ^ k * z ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := z) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩


end Baseball6438.ForcedFive.Upstream

namespace Baseball6438.ForcedFive
open SingleThreeCore

abbrev factor (r : ℕ) : ℚ := ((r:ℚ)+1)/r
abbrev cap (r : ℕ) : ℚ := ((r:ℚ)+1)/(r-1)
abbrev large (r : ℕ) : ℚ := (14*r:ℚ)/(14*r-2)
def ks : List ℕ := [2,4,6,8,12]
def opt (d r k : ℕ) : ℚ := if trial (k*r-1) then chainBound d (k*r-1) else 1

theorem expand (d r : ℕ) : chainBound (d+1) r =
    factor r * (ks.map (opt d r)).foldl max (large r) := rfl

private theorem fold_init (xs : List ℚ) (a : ℚ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left _ _).trans (ih _)

private theorem fold_mem (xs : List ℚ) (a t : ℚ) (ht : t ∈ xs) : t ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at ht
  | cons x xs ih =>
    rcases List.mem_cons.mp ht with h | h
    · subst t; exact (le_max_right _ _).trans (fold_init _ _)
    · exact ih _ h

private theorem fold_upper (xs : List ℚ) (a b : ℚ) (ha : a ≤ b)
    (hx : ∀ x ∈ xs, x ≤ b) : xs.foldl max a ≤ b := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    apply ih _ (max_le ha (hx _ List.mem_cons_self))
    exact fun t ht => hx t (List.mem_cons_of_mem x ht)

theorem large_eq {r : ℕ} (hr : 2 ≤ r) : large r = cap (14*r-1) := by
  have h : 1 ≤ 14*r := by omega
  unfold large cap
  rw [Nat.cast_sub h]
  push_cast
  ring_nf

theorem cap_anti {r s : ℕ} (hr : 2 ≤ r) (hs : r ≤ s) : cap s ≤ cap r := by
  have h : (2:ℚ) ≤ r := by exact_mod_cast hr
  have h' : (r:ℚ) ≤ s := by exact_mod_cast hs
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem intermediate {r s : ℕ} (hr : 2 ≤ r) (hs : 2*r ≤ s+1) :
    cap s ≤ (r:ℚ)/(r-1) := by
  have h : (2:ℚ) ≤ r := by exact_mod_cast hr
  have h' : (2:ℚ)*r ≤ s+1 := by exact_mod_cast hs
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem lower {r : ℕ} (hr : 2 ≤ r) (d : ℕ) : factor r ≤ chainBound d r := by
  have h : (2:ℚ) ≤ r := by exact_mod_cast hr
  cases d with
  | zero =>
    change factor r ≤ cap r
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  | succ d =>
    rw [expand]
    have hx : 1 ≤ large r := by apply (le_div_iff₀ (by linarith)).mpr; linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (hx.trans (fold_init (ks.map (opt d r)) _)) (show 0 ≤ factor r by unfold factor; positivity)

theorem upper (d r : ℕ) (hr : 2 ≤ r) : chainBound d r ≤ cap r := by
  induction d generalizing r with
  | zero => exact le_rfl
  | succ d ih =>
    have h : (2:ℚ) ≤ r := by exact_mod_cast hr
    have ht : 1 ≤ (r:ℚ)/(r-1) := by apply (le_div_iff₀ (by linarith)).mpr; linarith
    have hx : (ks.map (opt d r)).foldl max (large r) ≤ (r:ℚ)/(r-1) := by
      apply fold_upper
      · rw [large_eq hr]; exact intermediate hr (by omega)
      · intro t ht'
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht'
        have hk2 : 2 ≤ k := by simp [ks] at hk; omega
        have hkr := Nat.mul_le_mul_right r hk2
        unfold opt
        split
        · exact (ih _ (by omega)).trans (intermediate hr (by omega))
        · exact ht
    calc chainBound (d+1) r ≤ factor r * ((r:ℚ)/(r-1)) := by
           rw [expand]; exact mul_le_mul_of_nonneg_left hx (by unfold factor; positivity)
         _ = cap r := by unfold factor cap; field_simp

theorem decreasing (d r : ℕ) (hr : 2 ≤ r) : chainBound (d+1) r ≤ chainBound d r := by
  induction d generalizing r with
  | zero => exact upper 1 r hr
  | succ d ih =>
    rw [expand (d+1),expand d]
    apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
    apply fold_upper
    · exact fold_init _ _
    · intro t ht
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      have h2 : 2 ≤ k := by simp [ks] at hk; omega
      have hkr := Nat.mul_le_mul_right r h2
      have hopt : opt (d+1) r k ≤ opt d r k := by
        unfold opt; split
        · exact ih _ (by omega)
        · exact le_rfl
      exact hopt.trans (fold_mem _ _ _ (List.mem_map.mpr ⟨k,hk,rfl⟩))

theorem prime_trial {p : ℕ} (hp : p.Prime) : trial p = true := by
  unfold trial
  apply List.all_eq_true.mpr
  intro l hl
  have hlp : l.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst l <;> decide
  by_cases hd : l ∣ p
  · have := (Nat.prime_dvd_prime_iff_eq hlp hp).mp hd; subst l; simp
  · have : p % l ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [this]

theorem edge {r p : ℕ} (hr : 7 ≤ r) (hrp : r.Prime) (hpp : p.Prime) (hp : 7 ≤ p)
    (hdiv : r ∣ p+1) (no5 : ¬ 5 ∣ p+1) :
    factor r * chainBound 3 p ≤ chainBound 3 r := by
  obtain ⟨k,hk⟩ := hdiv
  have hk' : p+1 = k*r := by simpa [Nat.mul_comm] using hk
  have ho := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
  have hor := Nat.odd_iff.mp (hrp.odd_of_ne_two (by omega))
  have hmod := congrArg (· % 2) hk'
  rw [Nat.mul_mod, hor] at hmod
  have hke : k % 2 = 0 := by omega
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk'
  have hk10 : k ≠ 10 := by rintro rfl; exact no5 (hk' ▸ ⟨2*r,by omega⟩)
  have hcases : k ∈ ks ∨ 14 ≤ k := by simp [ks]; omega
  rw [show 3=2+1 from rfl,expand 2 r]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
  rcases hcases with h | h
  · have heq : opt 2 r k = chainBound 2 p := by
      unfold opt
      rw [show k*r-1=p by omega,prime_trial hpp]; simp
    exact (decreasing 2 p (by omega)).trans (fold_mem _ _ _ (List.mem_map.mpr ⟨k,h,heq⟩))
  · have hkr := Nat.mul_le_mul_right r h
    apply (upper _ p (by omega)).trans
    apply le_trans _ (fold_init _ _)
    rw [large_eq (by omega : 2 ≤ r)]
    exact cap_anti (by omega) (by omega)

end Baseball6438.ForcedFive

namespace Baseball6438.ForcedFive
open Finset

/-- Upper bound for a finite sum of consecutive terms of a geometric series. -/
theorem geom (r A : ℚ) (hr : 0 ≤ r) (hA : 0 ≤ A) (hstep : 1+r*A ≤ A) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ A := by
  induction n with
  | zero => simpa using hA
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero, pow_succ', ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left ih hr]

def weight (x : ℕ × ℕ) : ℚ := 2 * (1/2 : ℚ)^x.1 * (1/3 : ℚ)^x.2

private theorem box (a b U V : ℕ) :
    ∑ i ∈ range U, ∑ j ∈ range V, weight (a+i,b+j) ≤
      6 * (1/2 : ℚ)^a * (1/3 : ℚ)^b := by
  have hi := geom (1/2) 2 (by norm_num) (by norm_num) (by norm_num) U
  have hj := geom (1/3) (3/2) (by norm_num) (by norm_num) (by norm_num) V
  calc
    ∑ i ∈ range U, ∑ j ∈ range V, weight (a+i,b+j) =
        (2 * (1/2:ℚ)^a * (1/3:ℚ)^b) *
        ((∑ i ∈ range U, (1/2:ℚ)^i) * ∑ j ∈ range V, (1/3:ℚ)^j) := by
          simp only [weight,pow_add]
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          apply sum_congr rfl
          intro i hi
          apply sum_congr rfl
          intro j hj
          ring
    _ ≤ _ := by
      have hs : 0 ≤ ∑ j ∈ range V, (1/3:ℚ)^j := sum_nonneg (fun j _ => by positivity)
      have hp := mul_le_mul hi hj hs (by norm_num)
      have hx := mul_le_mul_of_nonneg_left hp
        (show 0 ≤ 2 * (1/2:ℚ)^a * (1/3:ℚ)^b by positivity)
      linarith

private theorem shifted_box (X : Finset (ℕ × ℕ)) (a b : ℕ)
    (hX : ∀ x ∈ X, a ≤ x.1 ∧ b ≤ x.2) :
    ∑ x ∈ X, weight x ≤ 6*(1/2:ℚ)^a*(1/3:ℚ)^b := by
  classical
  let U := X.sup Prod.fst + 1
  let V := X.sup Prod.snd + 1
  let Y := (range U) ×ˢ (range V)
  let g : ℕ × ℕ → ℕ × ℕ := fun x => (a+x.1,b+x.2)
  have hsub : X ⊆ Y.image g := by
    intro x hx
    refine mem_image.mpr ⟨(x.1-a,x.2-b), mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
    · have := le_sup (f := Prod.fst) hx
      dsimp [U]
      omega
    · have := le_sup (f := Prod.snd) hx
      dsimp [V]
      omega
    · obtain ⟨h1,h2⟩ := hX x hx
      apply Prod.ext <;> dsimp [g] <;> omega
  calc
    ∑ x ∈ X, weight x ≤ ∑ x ∈ Y.image g, weight x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by unfold weight; positivity)
    _ = ∑ x ∈ Y, weight (g x) := by
      apply sum_image
      intro x _ y _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply Prod.ext <;> dsimp [g] at * <;> omega
    _ = ∑ i ∈ range U, ∑ j ∈ range V, weight (a+i,b+j) := sum_product _ _ _
    _ ≤ _ := box _ _ _ _

theorem tail_sum (X : Finset (ℕ × ℕ))
    (hout : ∀ x ∈ X, 16 ≤ x.1 ∨ 11 ≤ x.2) :
    ∑ x ∈ X, weight x ≤ 6/(2:ℚ)^16 + 2/(3:ℚ)^10 := by
  classical
  let A := X.filter (fun x => 16 ≤ x.1)
  let B := X.filter (fun x => ¬ 16 ≤ x.1)
  have ha := shifted_box A 16 0 (fun x hx => ⟨(mem_filter.mp hx).2, Nat.zero_le _⟩)
  have hb := shifted_box B 0 11 (fun x hx => ⟨Nat.zero_le _, (hout x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2⟩)
  have hs : (∑ x ∈ A, weight x) + (∑ x ∈ B, weight x) = ∑ x ∈ X, weight x :=
    sum_filter_add_sum_filter_not _ _ _
  norm_num at ha hb ⊢
  linarith

end Baseball6438.ForcedFive

namespace Baseball6438.ForcedFive
open Finset SingleThreeCore

private theorem prod_times_deficit {ι : Type*} (X : Finset ι) (w : ι → ℚ)
    (hw : ∀ x, 0 ≤ w x) : (∏ x ∈ X, (1+w x)) * (1-∑ x ∈ X, w x) ≤ 1 := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert x s hs ih =>
    rw [prod_insert hs,sum_insert hs]
    have hp : 0 ≤ ∏ t ∈ s, (1+w t) := prod_nonneg (fun t _ => by linarith [hw t])
    have hsum : 0 ≤ ∑ t ∈ s, w t := sum_nonneg (fun t _ => hw t)
    have hsmall : (1+w x) * (1-(w x+∑ t ∈ s,w t)) ≤ (1-∑ t ∈ s,w t) := by
      nlinarith [mul_nonneg (hw x) hsum, sq_nonneg (w x)]
    calc
      _ = (∏ t ∈ s, (1+w t)) * ((1+w x) * (1-(w x+∑ t ∈ s,w t))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall hp).trans ih

def root (x : ℕ × ℕ) : ℚ := rootBound (x.1+1) x.2

private theorem root_one (x : ℕ × ℕ) : 1 ≤ root x := by
  unfold root rootBound
  dsimp only []
  split
  next h =>
    obtain ⟨hr,_⟩ := h
    apply le_trans _ (lower (by omega) 3)
    unfold factor
    have hpos : 0 < ((2^(x.1+1)*3^x.2-1 : ℕ):ℚ) := by exact_mod_cast (show 0 < 2^(x.1+1)*3^x.2-1 by omega)
    apply (le_div_iff₀ hpos).mpr; linarith
  next => exact le_rfl

private theorem root_cap (x : ℕ × ℕ) : root x ≤ 1 + weight x := by
  unfold root rootBound
  dsimp only []
  split
  next h =>
    obtain ⟨hr,_⟩ := h
    apply (upper _ _ (by omega)).trans
    set a : ℕ := 2^(x.1+1)*3^x.2
    have ha : 8 ≤ a := by change 7 ≤ a-1 at hr; omega
    have hq : (8:ℚ) ≤ a := by exact_mod_cast ha
    have he : (a:ℚ) = 2*2^x.1*3^x.2 := by simp [a,pow_succ]; ring
    have hw : weight x = 4/(a:ℚ) := by
      unfold weight
      rw [he,one_div_pow,one_div_pow]
      field_simp
      <;> ring
    rw [hw]; unfold cap
    rw [Nat.cast_sub (by omega : 1 ≤ a)]; push_cast
    apply (div_le_iff₀ (by linarith)).mpr
    field_simp
    nlinarith
  next => have hn : 0 ≤ weight x := by unfold weight; positivity
          linarith

theorem root_product (X : Finset (ℕ × ℕ)) : ∏ x ∈ X, root x ≤ 187/100 := by
  classical
  let D := (range 16) ×ˢ (range 11)
  let A := X.filter (fun x => x ∈ D)
  let B := X.filter (fun x => x ∉ D)
  have hsub : A ⊆ D := fun x hx => (mem_filter.mp hx).2
  have hS : (∑ x ∈ B,weight x) ≤ tailSum := by
    apply tail_sum
    intro x hx
    have hh := (mem_filter.mp hx).2
    change x ∉ (range 16) ×ˢ (range 11) at hh
    simp only [mem_product,mem_range,not_and] at hh
    omega
  have hspos : (0:ℚ) < 1-tailSum := by norm_num [tailSum]
  have hden : (1-tailSum) ≤ (1-∑ x ∈ B,weight x) := by linarith
  have hB : ∏ x ∈ B,root x ≤ 1/(1-tailSum) := by
    apply (prod_le_prod (fun x _ => (root_one x).trans' (by norm_num)) (fun x _ => root_cap x)).trans
    apply (le_div_iff₀ hspos).mpr
    have hpos : 0 ≤ ∏ x ∈ B,(1+weight x) :=
      prod_nonneg (fun x _ => by unfold weight; positivity)
    exact (mul_le_mul_of_nonneg_left hden hpos).trans (prod_times_deficit B weight (fun x => by unfold weight; positivity))
  have hA : ∏ x ∈ A,root x ≤ smallProduct := by
    have h := prod_le_prod_of_subset_of_one_le hsub (fun x _ => (root_one x).trans' zero_le_one) (fun x _ _ => root_one x)
    apply h.trans
    exact le_of_eq (by decide +kernel : (∏ x ∈ (range 16) ×ˢ (range 11), root x) = smallProduct)
  have hpart : (∏ x ∈ A,root x) * (∏ x ∈ B,root x) = ∏ x ∈ X,root x :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← hpart]
  apply le_trans _ certificate.le
  rw [div_eq_mul_inv, ← one_div]
  apply mul_le_mul hA hB
  · exact prod_nonneg (fun x _ => (root_one x).trans' (by norm_num))
  · exact (prod_nonneg (fun x (_ : x ∈ A) => (root_one x).trans' (by norm_num))).trans hA

end Baseball6438.ForcedFive

namespace Baseball6438.ForcedFive
open Finset SingleThreeCore

/-- Each terminal prime is indexed by a pair of exponents, with the power of two
written as i+1. Equal indices determine equal primes. -/
theorem forest_reduction
    (rootEstimate : ∀ X : Finset (ℕ × ℕ), (∏ x ∈ X, rootBound (x.1+1) x.2) ≤ 187/100) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 7 ≤ p) →
    (∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, c ∣ p+1 → c ∈ P) →
    (∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q) →
    100 * (∏ p ∈ P, (p+1)) ≤ 187 * (∏ p ∈ P, p) := by
  classical
  intro P hP hclosed huniq
  obtain ⟨g,hg⟩ := Upstream.exists_child ({3}:Finset ℕ)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have no5 : ∀ p ∈ P, ¬ 5 ∣ p+1 := by
    intro p hp hd
    have hx := hP 5 (hclosed 5 (by decide) (by omega) p hp hd)
    omega
  have memc : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := by
    intro p hp h
    obtain ⟨hc,h2,h3⟩ := (hg p).2.2.1 h
    have h3' : g p ≠ 3 := by simpa using h3
    have h4 : g p ≠ 4 := by rintro hh; rw [hh] at hc; exact (by decide : ¬ Nat.Prime 4) hc
    have := hc.two_le
    exact hclosed _ hc (by omega) p hp (hg p).1
  have ratio (p : ℕ) (hp : p ∈ P) : 1 + 1/(p:ℚ) = factor p := by
    have ht : 0 < (p:ℚ) := by exact_mod_cast hpos p hp
    unfold factor
    field_simp
  let L := P.filter (fun p => g p ∉ P)
  have hpath : (∏ p ∈ P, (1 + 1/(p:ℚ))) ≤ ∏ q ∈ L, chainBound 3 q := by
    apply Upstream.path_bound g (chainBound 3) P.card P rfl hpos
    · intro p hp hc
      have hr := hP _ hc
      have hpr := hP p hp
      have := Upstream.two_mul_le hr.1 (by omega) hpr.1 (by omega) (hg p).1
      omega
    · intro p hp q hq hc h
      exact huniq _ (hP _ hc).1 (by have := (hP _ hc).2; omega) p hp q hq (hg p).1 (h ▸ (hg q).1)
    · intro p hp; rw [ratio _ hp]; exact lower (by have := (hP _ hp).2; omega) 3
    · intro p hp hc
      rw [ratio _ hc]
      have hrs := (hP _ hc)
      have hps := (hP _ hp)
      exact edge hrs.2 hrs.1 hps.1 hps.2 (hg p).1 (no5 _ hp)
  have factors (p : ℕ) (hp : p ∈ L) : ∃ x : ℕ × ℕ, p+1 = 2^(x.1+1)*3^x.2 := by
    obtain ⟨hpP,hgP⟩ := mem_filter.mp hp
    have h1 : g p = 1 := by by_contra h; exact hgP (memc _ hpP h)
    obtain ⟨i,j,hij⟩ := Upstream.two_pow_mul_pow_of_odd_primes_eq (z:=3) (by omega : p+1 ≠ 0)
      (fun c hc hc2 hd => mem_singleton.mp ((hg p).2.1 h1 c hc hc2 hd))
    have hh := Nat.odd_iff.mp ((hP p hpP).1.odd_of_ne_two (by have := (hP p hpP).2; omega))
    cases i with
    | zero =>
      have ho : Odd (3^j) := (by decide : Odd 3).pow
      have hodd := Nat.odd_iff.mp ho
      simp only [pow_zero, one_mul] at hij
      omega
    | succ i => exact ⟨(i,j),hij⟩
  let index (p : ℕ) := if hp : p ∈ L then (factors p hp).choose else (0,0)
  have key (p : ℕ) (hp : p ∈ L) : p+1 = 2^((index p).1+1)*3^(index p).2 := by
    simpa only [index,dif_pos hp] using (factors p hp).choose_spec
  have inj : ∀ a ∈ L, ∀ b ∈ L, index a = index b → a = b := by
    intro a ha b hb eq
    have hx := key a ha
    rw [eq,← key b hb] at hx
    omega
  let X := L.image index
  have hroot : (∏ q ∈ L,chainBound 3 q) = ∏ x ∈ X,rootBound (x.1+1) x.2 := by
    rw [show (∏ x ∈ X,rootBound (x.1+1) x.2) = ∏ p ∈ L,rootBound ((index p).1+1) (index p).2 from prod_image inj]
    apply prod_congr rfl
    intro p hp
    have hr := hP p (mem_filter.mp hp).1
    have hh := key p hp
    simp only [rootBound,← hh,Nat.add_sub_cancel,hr.2,prime_trial hr.1, and_self,if_true]
  have hrat := hpath.trans (hroot.le.trans (rootEstimate X))
  have hpr : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := prod_pos (fun p hp => by exact_mod_cast hpos p hp)
  have hdiv : (∏ p ∈ P,(1+1/(p:ℚ))) = (∏ p ∈ P,((p:ℚ)+1)) / ∏ p ∈ P,(p:ℚ) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl ratio
  rw [hdiv] at hrat
  have hh := (div_le_iff₀ hpr).mp hrat
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  linarith

end Baseball6438.ForcedFive

-- H1 copied verbatim from the head of PR #39419.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 7 ≤ p) →
    (∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, c ∣ p+1 → c ∈ P) →
    (∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q) →
    100 * (∏ p ∈ P, (p+1)) ≤ 187 * (∏ p ∈ P, p)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  Baseball6438.ForcedFive.forest_reduction Baseball6438.ForcedFive.root_product

#print axioms OMA.solution
