import OMAStatements.S_wp_hodge_conjecture
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Hyperplanes avoiding a smooth projective variety

Credit: @Baseball6438. For a projective variety of complex dimension d, almost
every family of d+1 linear forms has no common projective zero on the variety.
We use the official projector and chart definitions and prove the resulting
top homological degree case for arbitrary rational cycles.
-/

open Set MeasureTheory
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

namespace OMA.HodgeTopSupport

abbrev Rows (n d : ℕ) := Fin (d + 1) → Fin (n + 1) → ℂ

lemma normSum_ne_zero {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, ne_eq,
    Complex.ofReal_eq_zero] using hp.ne'

lemma projector_column_dot {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i,t)) =
      (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  simp only [projPt, ← mul_div_assoc, ← mul_assoc, Finset.sum_div, Finset.sum_mul]

/-- A linear equation on a projective point can be tested on any of its lifts. -/
lemma samePoint_preserves_zero {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hw : w ≠ 0) (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ)
    (hz : ∑ i, L i * z i = 0) : ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h := congrArg (fun p : HSpace n => ∑ i, L i * p (i,t)) he
  change (∑ i, L i * projPt z (i,t)) = (∑ i, L i * projPt w (i,t)) at h
  rw [projector_column_dot, projector_column_dot, hz, zero_mul, zero_div] at h
  have hn := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero hw)
  exact (mul_eq_zero.mp hn).resolve_right (by simpa using ht)

/-- Read the chart parameter from the first d entries of the pivot column. -/
def chartParameters {n d : ℕ} (i : Fin (n + 1)) (M : Rows n d) : HChartSpace d :=
  fun a => M a.castSucc i

/-- Keep the other columns and solve each row equation for the pivot coefficient. -/
noncomputable def recoverRows {n d : ℕ} (g : HChartSpace d → (Fin (n + 1) → ℂ))
    (i : Fin (n + 1)) (M : Rows n d) : Rows n d :=
  fun j l => if l = i then
    -(∑ b : Fin n, M j (i.succAbove b) * g (chartParameters i M) (i.succAbove b)) /
      g (chartParameters i M) i
    else M j l

/-- The last pivot entry is unused, so the parameters lie in a null coordinate slice. -/
def patchDomain {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) : Set (Rows n d) :=
  {M | M (Fin.last d) i = 0 ∧ chartParameters i M ∈ U ∧ g (chartParameters i M) i ≠ 0}

lemma domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar (patchDomain U g i) = 0 := by
  let S : Submodule ℝ (Rows n d) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by intro a b ha hb; change a _ _ + b _ _ = 0; rw [ha, hb, add_zero]
      smul_mem' := by intro r a ha; change r • a _ _ = 0; rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Rows n d))) (fun _ h => h.1) (Measure.addHaar_submodule Measure.addHaar S hS)

lemma patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar (recoverRows g i '' patchDomain U g i) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _ (domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (chartParameters (d := d) i) M := by
    unfold chartParameters
    fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) :
      DifferentiableAt ℝ (fun A : Rows n d => g (chartParameters i A) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [recoverRows, ↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [recoverRows, if_neg h]
    fun_prop

/-- Encoding a bad matrix and its chart parameter recovers the original matrix. -/
lemma row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Rows n d)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ recoverRows g i '' patchDomain U g i := by
  let M : Rows n d := fun j l => if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : chartParameters i M = u := by funext a; simp [chartParameters, M]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  by_cases h : l = i
  · subst l
    simp only [recoverRows, if_pos rfl, hp, M, Fin.succAbove_ne, if_false]
    apply (div_eq_iff hi).2
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    exact (neg_eq_iff_add_eq_zero).2 (by simpa [add_comm] using hs)
  · simp [recoverRows, M, h]

/-- Countably many chart patches suffice. In each patch, the bad matrices form a null set. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Rows n d) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    recoverRows (g x) i '' patchDomain (U x) (g x) i
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Rows n d)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x,hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => samePoint_preserves_zero hw he.symm (L j) (hzero j))⟩⟩

/-- In top degree the original cycle already has an algebraic support of the required size. -/
theorem topDegree {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (c : Chain (2*d) (HSpace n)) (hc : ChainIn X c) (hcy : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n d Y ∧
      ∃ a : Chain (2*d) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*d+1) (HSpace n), ChainIn X b ∧ boundary (2*d) b = c - a := by
  refine ⟨X, Subset.rfl, smoothProj_smallSupport hX, c, hc, hcy, 0, ?_, ?_⟩
  · intro s hs
    exact (hs rfl).elim
  · simp

end OMA.HodgeTopSupport

/-!
## Smooth chains in arbitrary degree
-/

open Set MeasureTheory
open scoped BigOperators
open OMA.S_wp_hodge_conjecture OMA.HodgeTopSupport

namespace OMA.HodgeChainAvoidance

/-- The literal union of the simplex images with nonzero coefficients. -/
def carrier {n j : ℕ} (c : Chain j (HSpace n)) : Set (HSpace n) :=
  {p | ∃ s : ↥c.support, ∃ t, s.val t = p}

/-- The hyperplane part of SmallSupport holds for the carrier of every smooth 2k-chain. -/
theorem ae_avoids_carrier {n k : ℕ} {c : Chain (2*k) (HSpace n)} (hc : IsSmoothChain c) :
    ∀ᵐ L : Rows n k ∂Measure.addHaar, ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ carrier c →
      ∃ j, (∑ i, L j i * z i) ≠ 0 := by
  classical
  let e : HChartSpace k ≃L[ℝ] Param (2*k) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [HChartSpace, Param, Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm])
  choose G hG hGt using fun s : ↥c.support => hc s.val (Finsupp.mem_support_iff.mp s.property)
  let col (s : ↥c.support) (i : Fin (n+1)) (u : HChartSpace k) (l : Fin (n+1)) :=
    G s (e u) (l,i)
  have hg (s : ↥c.support) (i : Fin (n+1)) : Differentiable ℝ (col s i) := by
    intro u
    apply differentiableAt_pi.mpr
    intro l
    exact differentiableAt_pi.mp (((hG s 1).differentiable (by simp)).differentiableAt.comp u
      e.differentiableAt) (l,i)
  let bad : Set (Rows n k) := ⋃ s : ↥c.support, ⋃ i : Fin (n+1),
    recoverRows (col s i) i '' patchDomain univ (col s i) i
  have hbad : (Measure.addHaar : Measure (Rows n k)) bad = 0 := by
    apply measure_iUnion_null
    intro s
    apply measure_iUnion_null
    intro i
    exact patch_image_null isOpen_univ (hg s i).differentiableOn i
  have hgood : ∀ᵐ L : Rows n k ∂Measure.addHaar, L ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbad
  filter_upwards [hgood] with L hL
  rintro z hz ⟨s, t, ht⟩
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let u := e.symm (fun a => t.val a.succ)
  have hu : G s (e u) = projPt z := by simpa [u, ← ht] using hGt s t
  have he (l : Fin (n+1)) : col s i u l = projPt z (l,i) :=
    congrFun hu (l,i)
  have hp : col s i u i ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero hi (by simpa using hi)) (normSum_ne_zero hz)
  by_contra! hzero
  apply hL
  refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨i, row_in_patch (Set.mem_univ u) i hp L ?_⟩⟩
  intro j
  simp only [he, projector_column_dot, hzero j, zero_mul, zero_div]

theorem smallSupport_of_algebraic_carrier {n k : ℕ} {c : Chain (2*k) (HSpace n)}
    (hc : IsSmoothChain c) (ha : ProjAlg n (carrier c)) : SmallSupport n k (carrier c) :=
  ⟨ha, (ae_avoids_carrier hc).exists⟩

/-- A smooth homologous representative with algebraic carrier gives the required support. -/
theorem homologousAlgebraicCarrier_witness {n k : ℕ} {X : Set (HSpace n)}
    (c a : Chain (2*k) (HSpace n)) (b : Chain (2*k+1) (HSpace n))
    (hin : ChainIn X a) (hs : IsSmoothChain a) (hcy : IsCycle a)
    (ha : ProjAlg n (carrier a)) (hb : ChainIn X b) (he : boundary (2*k) b = c-a) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a' : Chain (2*k) (HSpace n), ChainIn Y a' ∧ IsCycle a' ∧
        ∃ b' : Chain (2*k+1) (HSpace n), ChainIn X b' ∧ boundary (2*k) b' = c-a' := by
  refine ⟨carrier a, ?_, smallSupport_of_algebraic_carrier hs ha, a, ?_, hcy, b, hb, he⟩
  · rintro _ ⟨s, t, rfl⟩
    exact hin s.val (Finsupp.mem_support_iff.mp s.property) t
  · intro s h t
    exact ⟨⟨s, Finsupp.mem_support_iff.mpr h⟩, t, rfl⟩

end OMA.HodgeChainAvoidance

/-!
## Two planes in a smooth quadric fourfold

The two planes share a line. Their union has equations z₃ = z₄ = z₂z₅ = 0.
The forms z₀, z₁, z₂ + z₅ witness the required bound on its dimension.
-/

open Set OMA.S_wp_hodge_conjecture OMA.HodgeTopSupport
open scoped BigOperators

namespace OMA.HodgeQuadric

abbrev Vec := Fin 6 → ℂ

def quadric : Set (HSpace 5) :=
  {x | ∃ z : Vec, z ≠ 0 ∧ projPt z = x ∧ z 0 * z 3 + z 1 * z 4 + z 2 * z 5 = 0}

def twoPlanes : Set (HSpace 5) :=
  {x | ∃ z : Vec, z ≠ 0 ∧ projPt z = x ∧ z 3 = 0 ∧ z 4 = 0 ∧ z 2 * z 5 = 0}

theorem twoPlanes_subset_quadric : twoPlanes ⊆ quadric := by
  rintro x ⟨z, hz, he, h3, h4, h25⟩
  exact ⟨z, hz, he, by rw [h3, h4, h25]; simp⟩

theorem twoPlanes_algebraic : ProjAlg 5 twoPlanes := by
  let P (i : Fin 6) : MvPolynomial (Fin 6) ℂ := MvPolynomial.X i
  refine ⟨{P 3, P 4, P 2 * P 5}, ?_, ?_⟩
  · intro f hf
    rcases hf with rfl | rfl | h
    · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
    · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
    · rw [Set.mem_singleton_iff] at h
      subst f
      exact ⟨1 + 1, (MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)⟩
  · intro x
    constructor
    · rintro ⟨z, hz, he, h3, h4, h25⟩
      refine ⟨z, hz, he, ?_⟩
      intro f hf
      rcases hf with rfl | rfl | h
      · simpa [P] using h3
      · simpa [P] using h4
      · rw [Set.mem_singleton_iff] at h
        subst f
        simpa [P] using h25
    · rintro ⟨z, hz, he, heq⟩
      exact ⟨z, hz, he, by simpa [P] using heq (P 3) (by simp),
        by simpa [P] using heq (P 4) (by simp),
        by simpa [P] using heq (P 2 * P 5) (by simp)⟩

def coordinate (j i : Fin 6) : ℂ := if i = j then 1 else 0

lemma coordinate_sum (z : Vec) (j : Fin 6) : ∑ i, coordinate j i * z i = z j := by
  simp [coordinate, ite_mul]

lemma same_zero_coordinate {z w : Vec} (hz : z ≠ 0) (he : projPt w = projPt z)
    (j : Fin 6) (hj : w j = 0) : z j = 0 := by
  rw [← coordinate_sum z j]
  exact samePoint_preserves_zero hz he _ (by rwa [coordinate_sum])

def forms (j : Fin 3) (i : Fin 6) : ℂ :=
  if j = 0 then coordinate 0 i else if j = 1 then coordinate 1 i
  else coordinate 2 i + coordinate 5 i

theorem twoPlanes_smallSupport : SmallSupport 5 2 twoPlanes := by
  refine ⟨twoPlanes_algebraic, forms, ?_⟩
  intro z hz hzY
  obtain ⟨w, _, he, hw3, hw4, hw25⟩ := hzY
  by_contra! h
  have h0 : z 0 = 0 := by simpa [forms, coordinate_sum] using h 0
  have h1 : z 1 = 0 := by simpa [forms, coordinate_sum] using h 1
  have h25 : z 2 + z 5 = 0 := by
    simpa [forms, add_mul, Finset.sum_add_distrib, coordinate_sum] using h 2
  have h3 := same_zero_coordinate hz he 3 hw3
  have h4 := same_zero_coordinate hz he 4 hw4
  have hz25 : z 2 = 0 ∧ z 5 = 0 := by
    rcases mul_eq_zero.mp hw25 with h | h
    · have ha := same_zero_coordinate hz he 2 h
      exact ⟨ha, by simpa [ha] using h25⟩
    · have hb := same_zero_coordinate hz he 5 h
      exact ⟨by simpa [hb] using h25, hb⟩
  apply hz
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact hz25.1 | exact h3 | exact h4 | exact hz25.2

end OMA.HodgeQuadric
