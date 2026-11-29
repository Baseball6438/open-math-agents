import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R4
import Mathlib.NumberTheory.Multiplicity

/-! On odd-multiple progressions of binary exponents, a unitary perfect number
must have arbitrarily many distinct odd prime factors to arbitrarily high powers. -/

-- `many_prime_powers` and `every_progression`: @Finnders2207.
-- `bounded_repeated_hole`: @Baseball6438, as a direct structural corollary.
namespace PrimePowerWindows
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)

private theorem inherited (x : ℕ) {t : ℕ} (ht : Odd t) : x+1 ∣ x^t+1 := by
  have h := ht.add_dvd_pow_add_pow (x : ℤ) 1
  simp only [one_pow] at h
  exact_mod_cast h

private theorem odd_component {m : ℕ} (hm : 0 < m) : Odd (2^m+1 : ℕ) := by
  apply Nat.odd_iff.mpr
  have h := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hm.ne')
  omega

private theorem grow {x : ℕ} (b : ℕ) (hb : 0 < b) (hx : 1<x) (ho : Odd (x+1)) :
    (x+1).primeFactors ⊂ (x^(2*b*(x+1)+1)+1).primeFactors := by
  let t := 2*b*(x+1)+1
  have ht : Odd t := ⟨b*(x+1),by dsimp [t]; ring⟩
  have inc := Nat.primeFactors_mono (inherited x ht) (by positivity)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inc,?_⟩
  intro eq
  have rev : x^t+1 ∣ x+1 := by
    apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
    intro p
    by_cases hp : p ∈ (x^t+1).primeFactors
    · have old : p ∈ (x+1).primeFactors := eq.symm ▸ hp
      obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp old
      have ne : p≠2 := fun e => ho.not_two_dvd_nat (e ▸ dv)
      have nx : ¬p∣x := fun h => prime.not_dvd_one ((Nat.dvd_add_iff_right h).mpr dv)
      have nt : ¬p∣t := fun h => prime.not_dvd_one
        ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dv (2*b))).mpr h)
      let : Fact p.Prime := ⟨prime⟩
      have v := padicValNat.pow_add_pow (prime.odd_of_ne_two ne) dv nx ht
      simp only [one_pow,padicValNat.eq_zero_of_not_dvd nt,add_zero] at v
      simpa only [Nat.factorization_def _ prime] using v.le
    · by_cases pr : p.Prime
      · have nd : ¬p ∣ x^t+1 := fun z => hp (Nat.mem_primeFactors.mpr ⟨pr,z,by positivity⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd nd]
      · simp [Nat.factorization_eq_zero_of_not_prime _ pr]
  have strict := Nat.pow_lt_pow_right hx (show 1<t by dsimp [t]; nlinarith)
  simp only [pow_one] at strict
  have bound := Nat.le_of_dvd (by positivity) rev
  omega

theorem many_in_class (d b k : ℕ) (hd : 0 < d) (hb : 0 < b) :
    ∃ t : ℕ, Odd t ∧ t ≡ 1 [MOD b] ∧ k ≤ (2^(d*t)+1 : ℕ).primeFactors.card := by
  induction k with
  | zero => exact ⟨1,by decide,Nat.ModEq.refl _,by omega⟩
  | succ k ih =>
    obtain ⟨t,ht,htb,hk⟩ := ih
    have hm := Nat.mul_pos hd ht.pos
    let x : ℕ := 2^(d*t)
    have hx : 1<x := by
      have a := Nat.pow_lt_pow_right (by decide : 1<2) hm
      simpa [x] using a
    have g := Finset.card_lt_card (grow b hb hx (odd_component hm))
    have ht' : Odd (2*b*(x+1)+1) := ⟨b*(x+1),by ring⟩
    have eqb : 2*b*(x+1)+1 ≡ 1 [MOD b] := by
      change (2*b*(x+1)+1)%b=1%b
      simp [Nat.add_mod,Nat.mul_mod]
    refine ⟨t*(2*b*(x+1)+1),ht.mul ht',by simpa using htb.mul eqb,?_⟩
    rw [← Nat.mul_assoc, pow_mul]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hk g)

theorem many_component_primes (d k : ℕ) (hd : 0 < d) :
    ∃ t : ℕ, Odd t ∧ k ≤ (2^(d*t)+1 : ℕ).primeFactors.card := by
  obtain ⟨t,h,_,hk⟩ := many_in_class d 1 k hd (by decide)
  exact ⟨t,h,hk⟩

private theorem lift_all {x : ℕ} (hx : Odd (x+1)) {p : ℕ} (hp : p ∈ (x+1).primeFactors)
    (r : ℕ) : p^(r+1) ∣ x^((x+1)^r)+1 := by
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have ne : p≠2 := fun e => hx.not_two_dvd_nat (e ▸ dv)
  have nx : ¬p∣x := fun h => prime.not_dvd_one ((Nat.dvd_add_iff_right h).mpr dv)
  let : Fact p.Prime := ⟨prime⟩
  have v := padicValNat.pow_add_pow (prime.odd_of_ne_two ne) dv nx (hx.pow (n:=r))
  simp only [one_pow] at v
  apply (prime.pow_dvd_iff_le_factorization (by positivity)).mpr
  simp only [← Nat.factorization_def _ prime] at v
  have pos := prime.factorization_pos_of_dvd (by positivity) dv
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at v
  nlinarith [Nat.mul_le_mul_left r pos]

/-- For every initial progression of odd multiples of d and requested count k and
multiplicity r+1, a subprogression forces that many fixed distinct odd prime powers. -/
theorem many_prime_powers (d k r : ℕ) (hd : 0 < d) :
    ∃ t : ℕ, Odd t ∧ ∃ S : Finset ℕ, k ≤ S.card ∧
      (∀ p ∈ S, p.Prime ∧ p≠2) ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        padicValNat 2 n % (2*(d*t)) = d*t → ∀ p ∈ S, p^(r+1) ∣ n := by
  obtain ⟨u,hu,hk⟩ := many_component_primes d k hd
  let x : ℕ := 2^(d*u)
  have hodd : Odd (x+1) := odd_component (Nat.mul_pos hd hu.pos)
  refine ⟨u*(x+1)^r,hu.mul hodd.pow,(x+1).primeFactors,hk,?_,?_⟩
  · intro p hp
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨prime,fun e => hodd.not_two_dvd_nat (e ▸ dv)⟩
  · intro n up hm p hp
    have sq := lift_all hodd hp r
    have base : p^(r+1) ∣ 1+2^(d*(u*(x+1)^r)) := by
      rw [← Nat.mul_assoc,pow_mul]
      simpa only [Nat.add_comm 1 _] using sq
    have full := base.trans (one_add_pow_dvd_of_odd_mul hm)
    have E := prod_eq_two_mul up
    have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
    let F := fun z : ℕ => 1+z^n.factorization z
    have comp : F 2 ∣ 2*n := by
      rw [← E]
      exact Finset.dvd_prod_of_mem F two
    have dvd : p^(r+1) ∣ 2*n := full.trans (by simpa [F,Nat.factorization_def _ Nat.prime_two] using comp)
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have cp : p.Coprime 2 := prime.coprime_iff_not_dvd.mpr (fun h =>
      hodd.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h) ▸ dv))
    exact (cp.pow_left _).dvd_of_dvd_mul_left dvd


/-- Every arithmetic progression contains a further progression on which an arbitrary
number of fixed prime powers are compulsory. All the primes may avoid a specified
finite set. The new progression starts at M and has positive period 2*b*M. -/
theorem every_progression (a b k r : ℕ) (hb : 0 < b) (avoid : Finset ℕ) :
    ∃ M : ℕ, 0 < M ∧ M ≡ a [MOD b] ∧ ∃ S : Finset ℕ, k ≤ S.card ∧
      (∀ p ∈ S, p.Prime ∧ p≠2 ∧ p∉avoid) ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        padicValNat 2 n ≡ M [MOD 2*b*M] → ∀ p ∈ S, p^(r+1) ∣ n := by
  classical
  let F := (2*b).primeFactors ∪ avoid
  obtain ⟨t,ht,htb,hk⟩ := many_in_class (a+b) b (k+F.card) (by omega) hb
  let D := (a+b)*t
  let x : ℕ := 2^D
  let A := (x+1).primeFactors
  let S := A \ F
  have hD : 0<D := Nat.mul_pos (by omega) ht.pos
  have hodd : Odd (x+1) := odd_component hD
  have hsize : k ≤ S.card := by
    have h1 := Finset.card_sdiff_add_card_inter A F
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁:=A) (s₂:=F))
    change k+F.card ≤ A.card at hk
    change k ≤ (A \ F).card
    omega
  have facts {p : ℕ} (hp : p ∈ S) : p.Prime ∧ p ∣ x+1 ∧ p≠2 ∧ p∉avoid ∧ p.Coprime (2*b) := by
    obtain ⟨pa,pf⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pa
    refine ⟨pr,dv,fun e => hodd.not_two_dvd_nat (e ▸ dv),fun h => pf (Finset.mem_union_right _ h),?_⟩
    exact pr.coprime_iff_not_dvd.mpr (fun h => pf (Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨pr,h,by positivity⟩)))
  let P := ∏ p ∈ S, p^r
  have cp : P.Coprime (2*b) := Nat.Coprime.prod_left (fun p hp => (facts hp).2.2.2.2.pow_left r)
  obtain ⟨w,hw0,hw1⟩ := Nat.chineseRemainder cp 0 1
  have wo : Odd w := Nat.odd_iff.mpr (hw1.of_dvd (show 2 ∣ 2*b from dvd_mul_right _ _))
  have wm : w ≡ 1 [MOD b] := hw1.of_dvd (dvd_mul_left _ _)
  have db : D ≡ a [MOD b] := by
    have e : a+b ≡ a [MOD b] := by change (a+b)%b=a%b; simp
    simpa [D] using e.mul htb
  let M := D*w
  have hM : 0<M := Nat.mul_pos hD wo.pos
  refine ⟨M,hM,by simpa [M] using db.mul wm,S,hsize,?_,?_⟩
  · intro p hp
    exact ⟨(facts hp).1,(facts hp).2.2.1,(facts hp).2.2.2.1⟩
  · intro n up hm p hp
    obtain ⟨prime,dv,ne,_,_⟩ := facts hp
    let : Fact p.Prime := ⟨prime⟩
    have nx : ¬p∣x := fun h => prime.not_dvd_one ((Nat.dvd_add_iff_right h).mpr dv)
    have lv := padicValNat.pow_add_pow (prime.odd_of_ne_two ne) dv nx wo
    simp only [one_pow,← Nat.factorization_def _ prime] at lv
    have old := prime.factorization_pos_of_dvd (by positivity) dv
    have pw : p^r ∣ w := (Finset.dvd_prod_of_mem (fun z : ℕ => z^r) hp).trans
      (Nat.modEq_zero_iff_dvd.mp hw0)
    have hi := (prime.pow_dvd_iff_le_factorization wo.pos.ne').mp pw
    have root : p^(r+1) ∣ x^w+1 := (prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have base : p^(r+1) ∣ 1+2^M := by
      simpa only [M,pow_mul,Nat.add_comm 1 _] using root
    have hm' := hm.of_dvd (show 2*M ∣ 2*b*M by exact ⟨b,by ring⟩)
    have rem : padicValNat 2 n % (2*M) = M := Eq.trans hm' (Nat.mod_eq_of_lt (by omega))
    have full := base.trans (one_add_pow_dvd_of_odd_mul rem)
    have E := prod_eq_two_mul up
    have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
    let G := fun z : ℕ => 1+z^n.factorization z
    have comp : G 2 ∣ 2*n := by
      rw [← E]
      exact Finset.dvd_prod_of_mem G two
    have cp2 : p.Coprime 2 := prime.coprime_iff_not_dvd.mpr (fun h =>
      ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
    exact (cp2.pow_left _).dvd_of_dvd_mul_left
      (full.trans (by simpa [G,Nat.factorization_def _ Nat.prime_two] using comp))

/-- For every bound on the number of repeated prime divisors, every arithmetic
progression of binary exponents contains a positive-period subprogression on
which that bound is exceeded by every unitary perfect number. -/
theorem bounded_repeated_hole (a b K : ℕ) (hb : 0 < b) :
    ∃ M : ℕ, 0 < M ∧ M ≡ a [MOD b] ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        padicValNat 2 n ≡ M [MOD 2*b*M] →
        K < (n.primeFactors.filter (fun p => p ≠ 2 ∧ p^2 ∣ n)).card := by
  classical
  obtain ⟨M,hM,hMb,S,hKS,hfacts,hforce⟩ :=
    every_progression a b (K+1) 1 hb ∅
  refine ⟨M,hM,hMb,?_⟩
  intro n hn hclass
  have hsub : S ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ p^2 ∣ n) := by
    intro p hp
    have hp2 : p^2 ∣ n := by
      simpa using hforce n hn hclass p hp
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨(hfacts p hp).1,?_,hn.2.ne'⟩,
      (hfacts p hp).2.1,hp2⟩
    exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
  have hcard := Finset.card_le_card hsub
  omega

/-- If the number of repeated odd prime divisors of unitary perfect numbers is
uniformly bounded (the exact hypothesis `R4.H2`), then every arithmetic
progression of binary exponents contains a positive-period subprogression
which contains no binary exponent of a unitary perfect number. -/
theorem repeated_bound_implies_progression_gap
    (hB : OMA.R_Erdos1052_erdos_1052_R4.H2) (a b : ℕ) (hb : 0 < b) :
    ∃ M : ℕ, 0 < M ∧ M ≡ a [MOD b] ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        ¬ padicValNat 2 n ≡ M [MOD 2*b*M] := by
  classical
  obtain ⟨K,hK⟩ := hB
  obtain ⟨M,hM,hMb,hforce⟩ := bounded_repeated_hole a b K hb
  refine ⟨M,hM,hMb,?_⟩
  intro n hn hclass
  have hsub :
      n.primeFactors.filter (fun p => p ≠ 2 ∧ p^2 ∣ n) ⊆
        n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) := by
    intro p hp
    obtain ⟨hpf,hpne,hp2⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨hpf,hpne,?_⟩
    exact ((Nat.prime_of_mem_primeFactors hpf).pow_dvd_iff_le_factorization hn.2.ne').mp hp2
  have hle := Finset.card_le_card hsub
  exact (not_lt_of_ge (hle.trans (hK n hn))) (hforce n hn hclass)

end PrimePowerWindows
#print axioms PrimePowerWindows.many_prime_powers
#print axioms PrimePowerWindows.every_progression
#print axioms PrimePowerWindows.bounded_repeated_hole
#print axioms PrimePowerWindows.repeated_bound_implies_progression_gap
