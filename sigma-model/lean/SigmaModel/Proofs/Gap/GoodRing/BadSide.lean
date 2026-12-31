module

public import SigmaModel.Statements.Gap.Annulus
public import SigmaModel.Proofs.Gap.GoodRing.SideRatio
public import SigmaModel.Proofs.Gap.GoodRing.TwoSided

/-!
# GapBadSide

Both bad-side tests have small unconditional probability, P2:L5982–5986. The event is
measurable and has probability at most `66` times the total variation distance between the
joint law of the piece and the outer set and the product of their marginals.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Gap GapBadSide

theorem GapBadSide.proof : GapBadSide.Stmt := by
  intro X _ v C c _ _ h Y U hYU
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have := isProbabilityMeasure_law h
  let rY : v.Array → (Y → X) := fun q x => q x
  let rU : v.Array → (U → X) := fun q x => q x
  have hrY : Measurable rY := measurable_pi_iff.2 fun x => measurable_pi_apply _
  have hrU : Measurable rU := measurable_pi_iff.2 fun x => measurable_pi_apply _
  let ext : (Y → X) × (U → X) → v.Array := fun p x =>
    if hx : x ∈ Y then p.1 ⟨x, hx⟩ else if hx' : x ∈ U then p.2 ⟨x, hx'⟩ else x₀
  have hext : Measurable ext := by
    refine measurable_pi_iff.2 fun x => ?_
    by_cases hx : x ∈ Y
    · simp only [ext, dite_eq_left hx]
      exact (measurable_pi_apply _).comp measurable_fst
    · by_cases hx' : x ∈ U
      · simp only [ext, dite_eq_right hx, dite_eq_left hx']
        exact (measurable_pi_apply _).comp measurable_snd
      · simp only [ext, dite_eq_right hx, dite_eq_right hx']
        exact measurable_const
  let H : (Y → X) × (U → X) → ℝ≥0∞ := fun p => ENNReal.ofReal (v.sideRatio Y U (ext p))
  have hH : Measurable H :=
    ENNReal.measurable_ofReal.comp ((measurable_sideRatio v Y U).comp hext)
  have hratio : ∀ q q' : v.Array, v.sideRatio Y U (probPatch Y q q') =
      v.sideRatio Y U (ext (rY q, rU q')) := by
    intro q q'
    refine sideRatio_congr v fun x hx => ?_
    by_cases hxY : x ∈ Y
    · simp [probPatch, ext, rY, hxY]
    · have hxU := (Finset.mem_union.1 hx).resolve_left hxY
      simp [probPatch, ext, rU, hxY, hxU]
  have hself : ∀ q : v.Array, v.sideRatio Y U q = v.sideRatio Y U (ext (rY q, rU q)) := by
    intro q
    rw [← hratio]
    congr 1
    funext x
    simp [probPatch]
  let ν₁ : Measure (Y → X) := v.law.map rY
  let ν₂ : Measure (U → X) := v.law.map rU
  have : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hrY.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff hrU.aemeasurable).2 inferInstance
  have hpair : Measurable fun q => (rY q, rU q) := hrY.prodMk hrU
  have hjoint : v.law.map (fun q => (rY q, rU q)) = (ν₁.prod ν₂).withDensity H := by
    ext A hA
    have hi : Measurable (A.indicator (1 : (Y → X) × (U → X) → ℝ≥0∞)) :=
      measurable_const.indicator hA
    rw [Measure.map_apply hpair hA, ← lintegral_indicator_one (hpair hA),
      withDensity_apply _ hA, ← lintegral_indicator hA]
    have hF : Measurable fun q => A.indicator (1 : (Y → X) × (U → X) → ℝ≥0∞) (rY q, rU q) :=
      hi.comp hpair
    have hGm : Measurable (A.indicator H) := hH.indicator hA
    change ∫⁻ q, A.indicator (1 : (Y → X) × (U → X) → ℝ≥0∞) (rY q, rU q) ∂v.law = _
    rw [lintegral_law_eq_sideRatio h hYU hF (fun a b hab => ?_), lintegral_prod _ hGm.aemeasurable]
    · rw [lintegral_map hGm.lintegral_prod_right' hrY]
      refine lintegral_congr fun a => ?_
      rw [lintegral_map (f := fun y => A.indicator H (rY a, y))
        (hGm.comp measurable_prodMk_left) hrU]
      refine lintegral_congr fun b => ?_
      have h1 : (rY (probPatch Y a b), rU (probPatch Y a b)) = (rY a, rU b) := by
        refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
        · simp [rY, probPatch]
        · simp [rU, probPatch, Finset.disjoint_right.1 hYU x.2]
      rw [h1, hratio]
      by_cases hm : (rY a, rU b) ∈ A
      · simp [hm, H]
      · simp [hm]
    · have h1 : (rY a, rU a) = (rY b, rU b) := by
        refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
        · exact hab x (Finset.mem_union_left _ x.2)
        · exact hab x (Finset.mem_union_right _ x.2)
      rw [h1]
  have : IsProbabilityMeasure ((ν₁.prod ν₂).withDensity H) :=
    hjoint ▸ (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
  have hfst : ((ν₁.prod ν₂).withDensity H).fst = ν₁ := by
    rw [← hjoint]
    exact Measure.fst_map_prodMk hrY hrU
  obtain ⟨hmeas, hle⟩ := measure_bad_le ν₁ ν₂ hH hfst
  have hbad : {q | v.badSide Y U q} = (fun q => (rY q, rU q)) ⁻¹'
      {p | 2 < H p ∨ 1 / 32 < ν₂ {b | H (p.1, b) < 1 / 2}} := by
    ext q
    have hlow : MeasurableSet {b | H (rY q, b) < 1 / 2} :=
      measurableSet_lt (hH.comp measurable_prodMk_left) measurable_const
    have h2 : (2 < v.sideRatio Y U q) ↔ 2 < H (rY q, rU q) := by
      rw [hself q]
      simp only [H]
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
    have h3 : v.law {q' | v.sideRatio Y U (probPatch Y q q') < 1 / 2} =
        ν₂ {b | H (rY q, b) < 1 / 2} := by
      rw [show ν₂ = v.law.map rU from rfl, Measure.map_apply hrU hlow]
      congr 1
      ext q'
      change v.sideRatio Y U (probPatch Y q q') < 1 / 2 ↔
        ENNReal.ofReal (v.sideRatio Y U (ext (rY q, rU q'))) < 1 / 2
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat]
      rw [hratio, h12, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    change (2 < v.sideRatio Y U q ∨
      1 / 32 < v.law {q' | v.sideRatio Y U (probPatch Y q q') < 1 / 2}) ↔ _
    rw [h2, h3]
    rfl
  refine ⟨hbad ▸ hpair hmeas, ?_⟩
  rw [hbad, ← Measure.map_apply hpair hmeas, hjoint]
  refine hle.trans_eq ?_
  rw [← hjoint]
  rfl

end SigmaModel
