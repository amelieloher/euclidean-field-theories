module

public import SigmaModel.Proofs.Loc.ActionDerivative.CompactIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Differentiation of the compact integrals in the grid motion, L6096 and L6114–L6117. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenGridRotation

/-- The first directional derivative of a compact parameter integral. -/
theorem compact_integral_hasDerivAt {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : E × D → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {g : Ω → D} (hg : Continuous g)
    {c : ℝ → E} {t : ℝ} {v : E} (hc : HasDerivAt c v t) :
    HasDerivAt (fun s => ∫ z, F (c s, g z) ∂μ)
      (∫ z, fderiv ℝ (fun x => F (x, g z)) (c t) v ∂μ) t := by
  obtain ⟨hs, he⟩ := LocDerivative.compact_integral μ hF hg
  have hi : Integrable (fun z => iteratedFDeriv ℝ 1 (fun x => F (x, g z)) (c t)) μ :=
    (((LocDerivative.continuous_section_jet hF hg 1).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ =>
    M (fun _ => v)) (he 1 (c t))
  rw [ContinuousMultilinearMap.integral_apply hi] at h
  simp only [iteratedFDeriv_one_apply] at h
  rw [← h]
  exact ((hs.differentiable (by simp) (c t)).hasFDerivAt).comp_hasDerivAt t hc

/-- A normalized integral of a continuous test against a positive continuous weight. -/
theorem integral_normalize_weight {Ω : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {w : Ω → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x) (F : Ω → ℝ) :
    (∫ x, F x ∂normalize (μ.withDensity (fun x => ENNReal.ofReal (w x)))) =
      (∫ x, w x * F x ∂μ) / (∫ x, w x ∂μ) := by
  rw [normalize, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.toReal_inv,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall hw₀) hw.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

end SigmaModel.ScreenGridRotation
