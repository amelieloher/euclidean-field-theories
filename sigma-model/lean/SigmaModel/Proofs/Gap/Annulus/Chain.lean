module

public import SigmaModel.Proofs.Gap.Annulus.Mass
public import SigmaModel.Proofs.Prob.Entropy.Density

/-!
# Entropy chain across a separating set (P2:L5970–5973)

`Ent(π_{I∪Y} | ϱ_{I∪Y}) ≤ Ent(π_Y | ϱ_Y) + Δ` when the conditional density on `I` depends on
the coordinates off `I ∪ Y` only up to the factor `exp Δ`. Used by GapRingEntropyBase.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapAnnulus

open Gap

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X}

/-- Comparison of the exterior conditional densities, transferred to the masses. -/
theorem Bounded.mass_cross (h : Bounded v) {I Y P : v.Sites} (hIY : Disjoint I Y)
    (hP : Disjoint I P) {Δ : ℝ}
    (hI : ∀ x y : v.Array, (∀ i ∉ Finset.univ \ (I ∪ Y), x i = y i) →
      Real.exp (-v.energy x) * v.mass (Finset.univ \ I) y ≤
        Real.exp Δ * (Real.exp (-v.energy y) * v.mass (Finset.univ \ I) x))
    (x : v.Array) :
    v.mass (I ∪ Y ∪ P) x * v.mass Y x ≤
      Real.exp Δ * (v.mass (I ∪ Y) x * v.mass (Y ∪ P) x) := by
  obtain ⟨lo, hi, _, hexp⟩ := h.exp_bounds
  set B := Finset.univ \ I with hB
  have hYB : Y ⊆ B := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hIY hi⟩
  have hYPB : Y ∪ P ⊆ B := Finset.union_subset hYB fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hP hi⟩
  have hint : ∀ S : v.Sites, Integrable (fun u => Real.exp (-v.energy (probPatch S x u)))
      (Measure.pi fun _ => v.base) := fun S =>
    integrable_of_between ((measurable_exp v).comp (Prescribed.measurable_patch_right S x))
      fun _ => hexp _
  have hmB : ∀ S : v.Sites, Integrable (fun u => v.mass B (probPatch S x u))
      (Measure.pi fun _ => v.base) := fun S =>
    h.integrable_mass B (Prescribed.measurable_patch_right S x)
  have h2 : ∀ u, v.mass B (probPatch (I ∪ Y) x u) = v.mass B (probPatch Y x u) := by
    intro u
    refine mass_congr v fun i hi => ?_
    have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
    simp [probPatch, hiI]
  have h1 : ∀ u, v.mass B (probPatch (I ∪ Y ∪ P) x u) = v.mass B (probPatch (Y ∪ P) x u) := by
    intro u
    refine mass_congr v fun i hi => ?_
    have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
    simp [probPatch, hiI]
  have hstep : ∀ u, Real.exp (-v.energy (probPatch (I ∪ Y ∪ P) x u)) * v.mass Y x ≤
      (Real.exp Δ * v.mass (I ∪ Y) x) * v.mass B (probPatch (Y ∪ P) x u) := by
    intro u
    have hpt : ∀ u', Real.exp (-v.energy (probPatch (I ∪ Y ∪ P) x u)) *
          v.mass B (probPatch Y x u') ≤
        Real.exp Δ * v.mass B (probPatch (Y ∪ P) x u) *
          Real.exp (-v.energy (probPatch (I ∪ Y) x u')) := by
      intro u'
      have := hI (probPatch (I ∪ Y ∪ P) x u) (probPatch (I ∪ Y) x u') (fun i hi => by
        have hi' : i ∈ I ∪ Y := by
          by_contra hc
          exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hc⟩)
        have h3 : i ∈ I ∪ Y ∪ P := Finset.mem_union_left P hi'
        unfold probPatch
        simp only [h3, hi', ite_true])
      rw [h2, h1] at this
      exact this.trans_eq (by ring)
    have hint' := integral_mono ((hmB Y).const_mul _) ((hint (I ∪ Y)).const_mul _) hpt
    rw [integral_const_mul, integral_const_mul, h.mass_tower hYB x] at hint'
    exact hint'.trans_eq (mul_right_comm _ _ _)
  have := integral_mono ((hint (I ∪ Y ∪ P)).mul_const _) ((hmB (Y ∪ P)).const_mul _) hstep
  rw [integral_mul_const, integral_const_mul, h.mass_tower hYPB x] at this
  exact this.trans_eq (mul_assoc _ _ _)

/-- The entropy of a marginal as an integral against the full prescribed law. -/
theorem Bounded.klDiv_marginal (h : Bounded v) {S P : v.Sites} (hSP : Disjoint S P)
    (q : v.Array) :
    klDiv (marginal (v.given P q) S) (marginal v.law S) ≠ ∞ ∧
      (klDiv (marginal (v.given P q) S) (marginal v.law S)).toReal =
        ∫ x, (Real.log (ratio v S P q x) - Real.log (ratio v S ∅ q x)) ∂v.given P q := by
  obtain ⟨a, b, ha, hab⟩ := h.ratio_bounds
  let ext : (S → X) → v.Array := fun z i => if hi : i ∈ S then z ⟨i, hi⟩ else q i
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ S
    · have he : (fun z => ext z i) = fun z => z ⟨i, hi⟩ := funext fun z => by simp [ext, hi]
      rw [he]
      exact measurable_pi_apply _
    · have he : (fun z => ext z i) = fun _ => q i := funext fun z => by simp [ext, hi]
      rw [he]
      exact measurable_const
  have hR : Measurable fun x : v.Array => S.restrict x := Finset.measurable_restrict S
  have hπ := h.isProbability_given P q
  have hϱ := h.isProbability_law
  have hmarg : ∀ μ : Measure v.Array, marginal μ S = μ.map (fun x => S.restrict x) :=
    fun _ => rfl
  have hμ : IsProbabilityMeasure (marginal (v.given P q) S) := by
    rw [hmarg]
    exact (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr hπ
  have hν : IsProbabilityMeasure (marginal v.law S) := by
    rw [hmarg]
    exact (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr hϱ
  have hp : Measurable fun z => ratio v S P q (ext z) := (measurable_ratio S P q).comp hext
  have hr : Measurable fun z => ratio v S ∅ q (ext z) := (measurable_ratio S ∅ q).comp hext
  have hνd : marginal v.law S = (Measure.pi fun _ : S => v.base).withDensity
      (fun z => ENNReal.ofReal (ratio v S ∅ q (ext z))) := by
    rw [← given_empty v q]
    exact h.marginal_given (Finset.disjoint_empty_right S) q q
  have hkl := ProbEntropy.klDiv_positive_densities (Measure.pi fun _ : S => v.base)
    (fun z => ratio v S P q (ext z)) (fun z => ratio v S ∅ q (ext z)) ha hp hr
    (fun z => ⟨(hab _ _ _ _).1, (hab _ _ _ _).2, (hab _ _ _ _).1, (hab _ _ _ _).2⟩)
    (marginal (v.given P q) S) (marginal v.law S) (h.marginal_given hSP q q) hνd
  refine ⟨hkl.1, hkl.2.trans ?_⟩
  have hback : ∀ (T : v.Sites) (x : v.Array),
      ratio v S T q (ext (S.restrict x)) = ratio v S T q x := by
    intro T x
    exact ratio_congr fun i hi => by simp [ext, hi]
  have hpull : ∀ T : v.Sites,
      ∫ z, Real.log (ratio v S T q (ext z)) ∂marginal (v.given P q) S =
        ∫ x, Real.log (ratio v S T q x) ∂v.given P q := by
    intro T
    have hm : Measurable fun z => Real.log (ratio v S T q (ext z)) :=
      ((measurable_ratio S T q).comp hext).log
    rw [hmarg, integral_map hR.aemeasurable hm.aestronglyMeasurable]
    simp only [hback]
  have hi : ∀ T : v.Sites,
      Integrable (fun x => Real.log (ratio v S T q x)) (v.given P q) := fun T =>
    ProbEntropy.integrable_log_between _ ha (measurable_ratio S T q) fun x => hab _ _ _ _
  rw [hpull, hpull, integral_sub (hi P) (hi ∅)]

/-- Entropy chain across the exterior of `I ∪ Y`, P2:L5970–5973. -/
theorem Bounded.klDiv_chain [MeasurableSingletonClass X] (h : Bounded v) {I Y P : v.Sites}
    (hIY : Disjoint I Y) (hP : Disjoint (I ∪ Y) P) (q : v.Array) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hI : ∀ x y : v.Array, (∀ i ∉ Finset.univ \ (I ∪ Y), x i = y i) →
      Real.exp (-v.energy x) * v.mass (Finset.univ \ I) y ≤
        Real.exp Δ * (Real.exp (-v.energy y) * v.mass (Finset.univ \ I) x)) :
    klDiv (marginal (v.given P q) (I ∪ Y)) (marginal v.law (I ∪ Y)) ≤
      klDiv (marginal (v.given P q) Y) (marginal v.law Y) + ENNReal.ofReal Δ := by
  obtain ⟨a, b, ha, hab⟩ := h.ratio_bounds
  obtain ⟨lo, hi, hlo, hmass⟩ := h.mass_bounds
  have hIP : Disjoint I P := hP.mono_left Finset.subset_union_left
  have hYP : Disjoint Y P := hP.mono_left Finset.subset_union_right
  have hZ := h.klDiv_marginal hP q
  have hY := h.klDiv_marginal hYP q
  have := h.isProbability_given P q
  have hint : ∀ S : v.Sites, Integrable
      (fun x => Real.log (ratio v S P q x) - Real.log (ratio v S ∅ q x)) (v.given P q) := by
    intro S
    exact (ProbEntropy.integrable_log_between _ ha (measurable_ratio S P q)
      fun x => hab _ _ _ _).sub (ProbEntropy.integrable_log_between _ ha
        (measurable_ratio S ∅ q) fun x => hab _ _ _ _)
  have hle : (klDiv (marginal (v.given P q) (I ∪ Y)) (marginal v.law (I ∪ Y))).toReal ≤
      (klDiv (marginal (v.given P q) Y) (marginal v.law Y)).toReal + Δ := by
    rw [hZ.2, hY.2]
    have hconst : (∫ x, (Real.log (ratio v Y P q x) - Real.log (ratio v Y ∅ q x) + Δ)
        ∂v.given P q) =
        (∫ x, (Real.log (ratio v Y P q x) - Real.log (ratio v Y ∅ q x)) ∂v.given P q) + Δ := by
      rw [integral_add (hint Y) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [← hconst]
    refine integral_mono_ae (hint _) ((hint Y).add (integrable_const _)) ?_
    filter_upwards [h.ae_given P q] with x hx
    have hpq : probPatch P q x = x := by
      funext i
      by_cases hi : i ∈ P
      · simp [probPatch, hi, hx i hi]
      · simp [probPatch, hi]
    have he : probPatch (∅ : v.Sites) q x = x := by
      funext i
      simp [probPatch]
    have hpos : ∀ (S : v.Sites) (z : v.Array), 0 < v.mass S z := fun S z =>
      hlo.trans_le (hmass S z).1
    have hcross := h.mass_cross hIY hIP hI x
    have hlog := Real.log_le_log (mul_pos (hpos _ _) (hpos _ _)) hcross
    rw [Real.log_mul (hpos _ _).ne' (hpos _ _).ne',
      Real.log_mul (Real.exp_pos _).ne' (mul_pos (hpos _ _) (hpos _ _)).ne', Real.log_exp,
      Real.log_mul (hpos _ _).ne' (hpos _ _).ne'] at hlog
    simp only [ratio, hpq, he, Finset.union_empty]
    rw [Real.log_div (hpos _ _).ne' (hpos _ _).ne', Real.log_div (hpos _ _).ne' (hpos _ _).ne',
      Real.log_div (hpos _ _).ne' (hpos _ _).ne', Real.log_div (hpos _ _).ne' (hpos _ _).ne']
    linarith
  rw [← ENNReal.ofReal_toReal hZ.1, ← ENNReal.ofReal_toReal hY.1,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hΔ]
  exact ENNReal.ofReal_le_ofReal hle

end SigmaModel.GapAnnulus
