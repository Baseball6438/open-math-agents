import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

namespace Baseball6438.Pell
abbrev A (p : ℕ) := QuadraticAlgebra (ZMod p) 23 0

theorem frobenius_unit {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hjac : jacobiSym 23 p = -1) :
    (⟨24,5⟩ : A p) ^ (p+1) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (A p) p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let f := algebraMap (ZMod p) (A p)
  let w : A p := QuadraticAlgebra.omega
  have w2 : w^2 = f 23 := by
    dsimp [w, f]; rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp
  have hj : legendreSym p 23 = -1 := by simpa only [jacobiSym.legendreSym.to_jacobiSym] using hjac
  have euler := legendreSym.eq_pow (p := p) 23
  rw [hj] at euler
  have h23 : (23 : ZMod p) ^ (p / 2) = -1 := by simpa using euler.symm
  have pw : w^p = -w := calc
    w^p = w^(2*(p/2)+1) := by congr 1; omega
    _ = -w := by rw [pow_succ, pow_mul, w2, ← map_pow, h23]; simp
  have hx : (⟨24,5⟩ : A p) = f 24 + f 5 * w := by
    dsimp [w, f]; ext <;> simp
  have h24 : (24 : ZMod p)^p = 24 := ZMod.pow_card _
  have h5 : (5 : ZMod p)^p = 5 := ZMod.pow_card _
  rw [pow_succ, hx, add_pow_char, mul_pow, ← map_pow, ← map_pow, h24, h5, pw]
  dsimp [w, f]; ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

def mult (m : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1*v.1 + 23*u.2*v.2) % m, (u.1*v.2 + u.2*v.1) % m)

def readPair (p : ℕ) (v : ℕ × ℕ) : A p := ⟨v.1, v.2⟩

theorem read_mult {p m : ℕ} (hpm : p ∣ m) (u v : ℕ × ℕ) :
    readPair p (mult m u v) = readPair p u * readPair p v := by
  have cast_mod (a : ℕ) : ((a % m : ℕ) : ZMod p) = (a : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ hpm)
  ext <;> simp [readPair, mult, cast_mod, QuadraticAlgebra.mk_mul_mk]

def binaryPower (m : ℕ) (u : ℕ × ℕ) : List Bool → ℕ × ℕ
  | [] => (1,0)
  | bit :: rest =>
    let half := binaryPower m u rest
    let sq := mult m half half
    if bit then mult m sq u else sq

theorem read_power {p m : ℕ} (hpm : p ∣ m) (u : ℕ × ℕ) (k : ℕ) :
    readPair p (binaryPower m u k.bits) = (readPair p u)^k := by
  induction k using Nat.binaryRec' with
  | zero => ext <;> simp [binaryPower, readPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | bit b k hn ih =>
    rw [Nat.bits_append_bit k b hn]
    cases b <;> simp [binaryPower, read_mult hpm, ih, Nat.bit, pow_succ, two_mul, pow_add]

def runPowers (m : ℕ) (u : ℕ × ℕ) : List ℕ → ℕ × ℕ
  | [] => u
  | k :: ks => runPowers m (binaryPower m u k.bits) ks

theorem read_run {p m : ℕ} (hpm : p ∣ m) (u : ℕ × ℕ) (ks : List ℕ) :
    readPair p (runPowers m u ks) = (readPair p u)^ks.prod := by
  induction ks generalizing u with
  | nil => simp [runPowers]
  | cons k ks ih => rw [runPowers, ih, read_power hpm, List.prod_cons, pow_mul]

def primeCaps (m bound : ℕ) : List ℕ :=
  (((List.range (bound+1)).filter Nat.Prime).map fun q => q^(Nat.log q (m+1)))

theorem smooth_dvd_caps {m bound t : ℕ} (ht : t ≠ 0) (htm : t ≤ m+1)
    (smooth : ∀ q ∈ t.primeFactors, q ≤ bound) : t ∣ (primeCaps m bound).prod := by
  let S := (Finset.range (bound+1)).filter Nat.Prime
  have sub : t.primeFactors ⊆ S := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := smooth q hq; omega),
      Nat.prime_of_mem_primeFactors hq⟩
  have factor_dvd (q : ℕ) (hq : q ∈ t.primeFactors) :
      q ^ t.factorization q ∣ q ^ (Nat.log q (m+1)) := by
    have qp := Nat.prime_of_mem_primeFactors hq
    exact pow_dvd_pow q (Nat.le_log_of_pow_le qp.one_lt
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero ht) (Nat.ordProj_dvd t q)).trans htm))
  have e : (primeCaps m bound).prod = ∏ q ∈ S, q ^ (Nat.log q (m+1)) := by
    let l := (List.range (bound+1)).filter (fun q => decide (Nat.Prime q))
    have hl : l.Nodup := List.nodup_range.filter _
    have hS : l.toFinset = S := by ext q; simp [l, S]
    simpa [l, primeCaps, hS] using
      (List.prod_toFinset (fun q => q ^ (Nat.log q (m+1))) hl).symm
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization ht]
  rw [e]
  exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ factor_dvd)
    (Finset.prod_dvd_prod_of_subset _ _ _ sub)

def certificate (m bound : ℕ) : Prop :=
  Nat.gcd m ((runPowers m (24,5) (primeCaps m bound)).1 + m - 1) = 1

theorem large_child_of_certificate {m bound : ℕ} (hm : m % 2 = 1)
    (hj : jacobiSym 23 m = -1) (check : certificate m bound) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ m ∧ q.Prime ∧ q ∣ p+1 ∧ bound < q := by
  obtain ⟨p, hp, hpm, hjp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  obtain hp2 | hodd := hp.eq_two_or_odd
  · subst p
    have := Nat.mod_eq_zero_of_dvd hpm
    omega
  by_contra hn
  have smooth : ∀ q ∈ (p+1).primeFactors, q ≤ bound := by
    intro q hq
    by_contra! h
    exact hn ⟨p,q,hp,hpm,Nat.prime_of_mem_primeFactors hq,Nat.dvd_of_mem_primeFactors hq,h⟩
  have hmpos : 0 < m := by omega
  obtain ⟨k,hk⟩ := smooth_dvd_caps (by omega : p+1 ≠ 0)
    (Nat.add_le_add_right (Nat.le_of_dvd hmpos hpm) 1) smooth
  have hh := read_run hpm (24,5) (primeCaps m bound)
  rw [hk, pow_mul, show readPair p (24, 5) = (⟨24,5⟩ : A p) by rfl,
    frobenius_unit hp hodd hjp, one_pow] at hh
  let x := (runPowers m (24,5) (primeCaps m bound)).1
  have hx : ((x : ℕ) : ZMod p) = 1 := congrArg QuadraticAlgebra.re hh
  have hz : ((m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpm
  have hcast : ((1 : ℕ) : ZMod p) = ((x + m : ℕ) : ZMod p) := by simp [hx,hz]
  have hd := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast).dvd'
  exact hp.not_dvd_one (check ▸ Nat.dvd_gcd hpm hd)

end Baseball6438.Pell
