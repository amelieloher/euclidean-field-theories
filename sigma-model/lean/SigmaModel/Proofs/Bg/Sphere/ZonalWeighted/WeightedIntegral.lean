module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differentiating the product kernel against a bounded test (L3280–L3282)
-/

public section

open MeasureTheory Set Metric ContinuousLinearMap
open scoped Topology

namespace SigmaModel.Bg.ZonalWeighted

variable {X P Ω E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

theorem hasFDerivAt_kernelIntegral {μ : Measure Ω} [IsFiniteMeasure μ]
    {K : X × P → ℝ} (hK : ContDiff ℝ 1 K)
    {η : Ω → P} (hη : Continuous η) {F : Ω → E} (hF : StronglyMeasurable F)
    (M : ℝ) (hM : ∀ v, ‖F v‖ ≤ M) (x : X) :
    HasFDerivAt (fun y => ∫ v, K (y, η v) • F v ∂μ)
      (∫ v, (fderiv ℝ (fun y => K (y, η v)) x).smulRight (F v) ∂μ) x ∧
    Integrable (fun v => (fderiv ℝ (fun y => K (y, η v)) x).smulRight (F v)) μ := by
  let D (q : X × Ω) := (fderiv ℝ K (q.1, η q.2)).comp (inl ℝ X P)
  have hD : Continuous D :=
    ((hK.continuous_fderiv (by simp)).comp
      (continuous_fst.prodMk (hη.comp continuous_snd))).clm_comp continuous_const
  have hslice (y : X) (v : Ω) : HasFDerivAt (fun a => K (a, η v)) (D (y, v)) y := by
    exact ((hK.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _))
  simp_rw [fun v => (hslice x v).fderiv]
  let s := closedBall x 1
  have hs : s ∈ 𝓝 x := closedBall_mem_nhds _ zero_lt_one
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).exists_bound_of_continuousOn
    hD.continuousOn
  have hm (y : X) : AEStronglyMeasurable (fun v => K (y, η v) • F v) μ :=
    (hK.continuous.comp (continuous_const.prodMk hη)).aestronglyMeasurable.smul
      hF.aestronglyMeasurable
  have hc : Continuous (fun v => K (x, η v)) := hK.continuous.comp (continuous_const.prodMk hη)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hFi : Integrable (fun v => K (x, η v) • F v) μ := by
    apply Integrable.of_bound (hm x) (C * max M 0)
    exact .of_forall fun v => by
      rw [norm_smul]
      exact mul_le_mul (hC v (mem_univ _)) ((hM v).trans (le_max_left _ _))
        (norm_nonneg _) ((norm_nonneg _).trans (hC v (mem_univ _)))
  have hDm (y : X) :
      AEStronglyMeasurable (fun v => (D (y, v)).smulRight (F v)) μ :=
    (smulRightL ℝ X E).continuous₂.comp_aestronglyMeasurable₂
      (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hF.aestronglyMeasurable
  have hb (v : Ω) (y : X) (hy : y ∈ s) :
      ‖(D (y, v)).smulRight (F v)‖ ≤ B * max M 0 := by
    rw [norm_smulRight_apply]
    exact mul_le_mul (hB (y, v) ⟨hy, mem_univ _⟩) ((hM v).trans (le_max_left _ _))
      (norm_nonneg _) ((norm_nonneg _).trans (hB (y, v) ⟨hy, mem_univ _⟩))
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le hs (.of_forall hm) hFi (hDm x)
    (.of_forall hb) (integrable_const (B * max M 0))
    (.of_forall fun v y _ => (hslice y v).smul_const (F v)), ?_⟩
  exact Integrable.of_bound (hDm x) _ (.of_forall fun v => hb v x (mem_closedBall_self zero_le_one))

end SigmaModel.Bg.ZonalWeighted
