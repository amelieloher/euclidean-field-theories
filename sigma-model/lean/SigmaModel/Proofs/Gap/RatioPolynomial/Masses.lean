module

public import SigmaModel.Statements.Gap.Density
public import SigmaModel.Proofs.Prob.Prescribed.Basic

/-!
# Integrating masses of a finite vertex law

Target: `GapRatioPolynomial`. The density chain rule of P2:L5778–5785 in terms of the
unnormalised integrals `VertexLaw.mass`, and the comparison of two conditional densities
by the direct influence bound (P2:L5780–5785, used at L6034–6037).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapRatioPolynomial

open Gap

variable {X : Type} [MeasurableSpace X] (v : VertexLaw X)

theorem mass_congr (P : v.Sites) {y y' : v.Array} (h : ∀ i ∈ P, y i = y' i) :
    v.mass P y = v.mass P y' := by
  unfold VertexLaw.mass
  rw [Prescribed.patch_eq_of_agree P h]

theorem given_empty (q : v.Array) : v.given ∅ q = v.law := by
  have h : probPatch ∅ q = id := by
    funext y i
    simp [probPatch]
  unfold VertexLaw.given VertexLaw.law probPrescribedLaw
  rw [h]
  simp

/-- Resampling the coordinates in `P` preserves the product law. -/
theorem measurePreserving_patch {I : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*}
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P : Finset I) :
    MeasurePreserving (fun p : (∀ i, Y i) × (∀ i, Y i) => probPatch P p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨Prescribed.measurable_patch P, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (Prescribed.measurable_patch P) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ i, Y i) × (∀ i, Y i) => probPatch P p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if i ∈ P then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if i ∈ P then Set.univ else s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, probPatch]
    constructor
    · intro h
      constructor <;> intro i <;> have hi := h i <;> split_ifs at hi ⊢ <;> trivial
    · intro h i
      have h1 := h.1 i
      have h2 := h.2 i
      split_ifs at h1 h2 ⊢ <;> assumption
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

variable (hpos : ∀ (S : v.Sites) (q : v.Array), 0 < v.mass S q)

include hpos

/-- Integrating the mass with more fixed coordinates gives the mass with fewer. -/
theorem integral_mass {P Q : v.Sites} (h : P ⊆ Q) (y : v.Array) :
    Integrable (fun t => v.mass Q (probPatch P y t)) (Measure.pi fun _ => v.base) ∧
    ∫ t, v.mass Q (probPatch P y t) ∂Measure.pi (fun _ => v.base) = v.mass P y := by
  set π := Measure.pi (fun _ : Site v.w v.w => v.base) with hπ
  set f : v.Array → ℝ := fun z => Real.exp (-v.energy (probPatch P y z)) with hf
  have hfi : Integrable f π := by
    by_contra hn
    exact (hpos P y).ne' (integral_undef hn)
  have hmp := measurePreserving_patch (fun _ : Site v.w v.w => v.base) Q
  have hcomp : Integrable (fun p : v.Array × v.Array => f (probPatch Q p.1 p.2))
      (π.prod π) := hmp.integrable_comp_of_integrable hfi
  have hpatch : ∀ t z : v.Array, probPatch Q (probPatch P y t) z =
      probPatch P y (probPatch Q t z) := by
    intro t z
    funext i
    by_cases hP : i ∈ P
    · simp [probPatch, hP, h hP]
    · by_cases hQ : i ∈ Q <;> simp [probPatch, hP, hQ]
  have heq : (fun t => v.mass Q (probPatch P y t)) =
      fun t => ∫ z, f (probPatch Q t z) ∂π := by
    funext t
    simp only [VertexLaw.mass, hf, hpatch, ← hπ]
  rw [heq]
  refine ⟨hcomp.integral_prod_left, ?_⟩
  rw [integral_integral (f := fun t z => f (probPatch Q t z)) hcomp]
  have := integral_map (μ := π.prod π) hmp.measurable.aemeasurable (f := f)
    (hmp.map_eq.symm ▸ hfi.aestronglyMeasurable)
  rw [hmp.map_eq] at this
  exact this.symm

/-- Two sided comparison of `mass (S ∪ P)` with `mass P`, when `Z ⊆ P` separates `S` from
the other free sites. The constant is the direct influence across `Z`. -/
theorem mass_sandwich (hdi : GapDirectInfluence.Stmt) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hinc : v.increments C c) {A S Z P : v.Sites} (hSA : S ⊆ A)
    (hZP : Z ⊆ P) (hPA : Disjoint P A) (q : v.Array) {K : ℝ}
    (hK : interaction C c A (Finset.univ \ (A ∪ Z)) ≤ K) :
    Real.exp (-K) * v.conditionalDensity S (Finset.univ \ A) q * v.mass P q ≤
        v.mass (S ∪ P) q ∧
      v.mass (S ∪ P) q ≤
        Real.exp K * v.conditionalDensity S (Finset.univ \ A) q * v.mass P q := by
  set B : v.Sites := Finset.univ \ A with hB
  set T : v.Sites := Finset.univ \ (A ∪ Z) with hT
  set g := v.conditionalDensity S B q with hg
  set π := Measure.pi (fun _ : Site v.w v.w => v.base) with hπ
  have hcd : ∀ y : v.Array, 0 < v.conditionalDensity S B y := fun y =>
    div_pos (hpos _ _) (hpos _ _)
  have hg0 : 0 < g := hcd q
  have hAT : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro i hiA hiT
    exact (Finset.mem_sdiff.mp hiT).2 (Finset.mem_union_left _ hiA)
  have hPB : P ⊆ B := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hPA hi⟩
  -- the pointwise comparison
  have hpt : ∀ t : v.Array,
      Real.exp (-K) * g * v.mass B (probPatch (S ∪ P) q t) ≤
          v.mass (S ∪ B) (probPatch (S ∪ P) q t) ∧
        v.mass (S ∪ B) (probPatch (S ∪ P) q t) ≤
          Real.exp K * g * v.mass B (probPatch (S ∪ P) q t) := by
    intro t
    set y := probPatch (S ∪ P) q t with hy
    set y' := probPatch T y q with hy'
    have hoff : ∀ x ∉ T, q x = y' x := fun x hx => by simp [hy', probPatch, hx]
    have hagree : ∀ i ∈ S ∪ B, y' i = y i := by
      intro i hi
      by_cases hiT : i ∈ T
      · simp [hy', probPatch, hiT]
      · have hiSP : i ∈ S ∪ P := by
          rcases Finset.mem_union.mp hi with hiS | hiB
          · exact Finset.mem_union_left _ hiS
          · have hiA : i ∉ A := (Finset.mem_sdiff.mp hiB).2
            have hiZ : i ∈ Z := by
              by_contra hiZ
              exact hiT (Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim hiA hiZ⟩)
            exact Finset.mem_union_right _ (hZP hiZ)
        simp [hy', hy, probPatch, hiT, hiSP]
    have h1 : v.mass (S ∪ B) y' = v.mass (S ∪ B) y := mass_congr v _ hagree
    have h2 : v.mass B y' = v.mass B y :=
      mass_congr v _ fun i hi => hagree i (Finset.mem_union_right _ hi)
    have hbound := (hdi X v C c hC hc hinc A T S hAT hSA q y' hoff).trans hK
    have hcdy : v.conditionalDensity S B y' = v.mass (S ∪ B) y / v.mass B y := by
      rw [VertexLaw.conditionalDensity, h1, h2]
    rw [← hB, ← hg, hcdy] at hbound
    have hm := hpos B y
    have hm' := hpos (S ∪ B) y
    set r := v.mass (S ∪ B) y / v.mass B y with hr
    have hr0 : 0 < r := div_pos hm' hm
    have habs := abs_le.mp hbound
    rw [Real.log_div hg0.ne' hr0.ne'] at habs
    have hlo : Real.exp (-K) * g ≤ r := by
      rw [← Real.exp_log hg0, ← Real.exp_add, ← Real.exp_log hr0, Real.exp_le_exp]
      linarith [habs.2]
    have hhi : r ≤ Real.exp K * g := by
      rw [← Real.exp_log hg0, ← Real.exp_add, ← Real.exp_log hr0, Real.exp_le_exp]
      linarith [habs.1]
    have hrm : r * v.mass B y = v.mass (S ∪ B) y := div_mul_cancel₀ _ hm.ne'
    rw [← hrm]
    exact ⟨mul_le_mul_of_nonneg_right hlo hm.le, mul_le_mul_of_nonneg_right hhi hm.le⟩
  have hsub : S ∪ P ⊆ S ∪ B := Finset.union_subset_union_right hPB
  obtain ⟨hi1, he1⟩ := integral_mass v hpos hsub q
  obtain ⟨hi2, he2⟩ := integral_mass v hpos hPB q
  have hB2 : ∀ t : v.Array, v.mass B (probPatch (S ∪ P) q t) = v.mass B (probPatch P q t) := by
    intro t
    refine mass_congr v _ fun i hi => ?_
    have hiS : i ∉ S := fun h => (Finset.mem_sdiff.mp hi).2 (hSA h)
    simp [probPatch, hiS]
  simp only [hB2] at hpt
  rw [← he1, ← he2, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hi2.const_mul _) hi1 fun t => (hpt t).1,
    integral_mono hi1 (hi2.const_mul _) fun t => (hpt t).2⟩

/-- Conditioning on far data changes the density of `S` given `Z` by a bounded factor,
written without quotients. -/
theorem mass_exchange (hdi : GapDirectInfluence.Stmt) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hinc : v.increments C c) {A S T Z : v.Sites} (hSA : S ⊆ A) (hZA : Disjoint Z A)
    (hTA : Disjoint T A) (q : v.Array) {K : ℝ}
    (hK : interaction C c A (Finset.univ \ (A ∪ Z)) ≤ K) :
    v.mass (S ∪ (Z ∪ T)) q * v.mass Z q ≤
      Real.exp (2 * K) * (v.mass (S ∪ Z) q * v.mass (Z ∪ T) q) := by
  have h1 := (mass_sandwich v hpos hdi hC hc hinc hSA (P := Z ∪ T)
    Finset.subset_union_left (Finset.disjoint_union_left.mpr ⟨hZA, hTA⟩) q hK).2
  have h2 := (mass_sandwich v hpos hdi hC hc hinc hSA (P := Z)
    Finset.Subset.rfl hZA q hK).1
  set g := v.conditionalDensity S (Finset.univ \ A) q
  have h3 : g * v.mass Z q ≤ Real.exp K * v.mass (S ∪ Z) q := by
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos K).le
    rwa [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul] at this
  have hz := hpos Z q
  have hzt := hpos (Z ∪ T) q
  calc v.mass (S ∪ (Z ∪ T)) q * v.mass Z q
      ≤ Real.exp K * g * v.mass (Z ∪ T) q * v.mass Z q :=
        mul_le_mul_of_nonneg_right h1 hz.le
    _ = Real.exp K * (g * v.mass Z q) * v.mass (Z ∪ T) q := by ring
    _ ≤ Real.exp K * (Real.exp K * v.mass (S ∪ Z) q) * v.mass (Z ∪ T) q := by
        gcongr
    _ = Real.exp (2 * K) * (v.mass (S ∪ Z) q * v.mass (Z ∪ T) q) := by
        rw [two_mul, Real.exp_add]
        ring

end SigmaModel.GapRatioPolynomial
