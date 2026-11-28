import Result764
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace Baseball6438.Erdos1052.Wheel
open Baseball6438.Pell

def wheel : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
def initialPowers : List ℕ := [2^1208, 3^765, wheel]

def block (j : ℕ) : List ℕ :=
  ((List.range 1000).map (fun i => 1000*j+i)).filter (fun t => t.Coprime wheel)

def exponent : ℕ → ℕ
  | 0 => initialPowers.prod
  | j+1 => exponent j * (block j).prod

def stage : ℕ → ℕ × ℕ
  | 0 => runPowers cofactor (24,5) initialPowers
  | j+1 => runPowers cofactor (stage j) (block j)

theorem value_at {p : ℕ} (hpc : p ∣ cofactor) (j : ℕ) :
    readPair p (stage j) = (⟨24,5⟩ : A p)^(exponent j) := by
  induction j with
  | zero => exact read_run hpc (24,5) initialPowers
  | succ j ih => rw [stage, read_run hpc, ih, exponent, pow_mul]

theorem divides_later {i j : ℕ} (h : i ≤ j) : exponent i ∣ exponent j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => exact ih.trans (dvd_mul_right _ _)

theorem covered {q : ℕ} (hp : q.Prime) (hb : q ≤ 1000000) : q ∣ exponent 1001 := by
  by_cases hw : q ∣ wheel
  · apply dvd_trans _ (divides_later (Nat.zero_le 1001))
    exact hw.trans (List.dvd_prod (show wheel ∈ initialPowers by simp [initialPowers]))
  have hm : q ∈ block (q/1000) := by
    simp only [block, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨q%1000, Nat.mod_lt _ (by decide), by omega⟩, hp.coprime_iff_not_dvd.mpr hw⟩
  have hd := (List.dvd_prod hm).trans (dvd_mul_left (block (q/1000)).prod (exponent (q/1000)))
  exact hd.trans (divides_later (i := q/1000+1) (by omega))

set_option maxRecDepth 8192 in
theorem small_successor_dvd {p : ℕ} (hp : p.Prime) (hd : p ∣ cofactor)
    (smooth : ∀ q, q.Prime → q ∣ p+1 → q ≤ 1000000)
    (simple : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q^2 ∣ p+1) :
    p+1 ∣ exponent 1001 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hpow
  have ple := Nat.le_of_dvd (show 0 < cofactor by decide +kernel) hd
  have size := (Nat.le_of_dvd (show 0 < p+1 by omega) hpow).trans (Nat.add_le_add_right ple 1)
  have prefix_dvd (x : ℕ) (hx : x ∈ initialPowers) : x ∣ exponent 1001 :=
    (List.dvd_prod hx).trans (divides_later (Nat.zero_le 1001))
  rcases eq_or_ne q 2 with rfl | h2
  · have lim : cofactor+1 < 2^1209 := by decide +kernel
    have lt : k < 1209 := by
      by_contra! hi
      exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hi)) (size.trans_lt lim)
    exact (pow_dvd_pow 2 (by omega : k ≤ 1208)).trans (prefix_dvd _ (by simp [initialPowers]))
  rcases eq_or_ne q 3 with rfl | h3
  · have lim : cofactor+1 < 3^766 := by decide +kernel
    have lt : k < 766 := by
      by_contra! hi
      exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hi)) (size.trans_lt lim)
    exact (pow_dvd_pow 3 (by omega : k ≤ 765)).trans (prefix_dvd _ (by simp [initialPowers]))
  have hk : k < 2 := by
    by_contra! hk
    exact simple q hq h2 h3 ((pow_dvd_pow q hk).trans hpow)
  interval_cases k
  · simp
  · simp only [pow_one] at hpow ⊢
    exact covered hq (smooth q hq hpow)
end Baseball6438.Erdos1052.Wheel
