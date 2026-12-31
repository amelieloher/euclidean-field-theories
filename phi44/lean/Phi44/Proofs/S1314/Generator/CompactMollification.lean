module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Support

/-! Compactly supported smooth approximations with uniform control of two derivatives. -/

noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff Convolution Topology Pointwise

namespace Phi44.Proofs.Generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem precompR_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F) := by
  ext r L
  rfl

/-- Mollification approximates a compact (C^2) test together with its first
and second derivatives, uniformly on the whole coordinate space. -/
public theorem compact_smooth_two_approx {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x, ‖g x - f x‖ ≤ ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let : PseudoMetricSpace (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let f₁ := fderiv ℝ f
  let f₂ := fderiv ℝ f₁
  have hf₁ := hf.fderiv_right (m := 1) (by norm_num)
  have hc₁ : HasCompactSupport f₁ := hc.fderiv ℝ
  have hc₂ : HasCompactSupport f₂ := hc₁.fderiv ℝ
  have huc := hc.uniformContinuous_of_continuous hf.continuous
  have huc₁ := hc₁.uniformContinuous_of_continuous hf₁.continuous
  have huc₂ := hc₂.uniformContinuous_of_continuous (hf₁.continuous_fderiv one_ne_zero)
  obtain ⟨r₀, hr₀, h₀⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.uniformContinuous_iff.mp huc₁ ε hε
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.uniformContinuous_iff.mp huc₂ ε hε
  let r := min r₀ (min r₁ r₂)
  have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  let ψ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let φ := ψ.normed μ
  let g := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  let g₁ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f₁
  let g₂ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f₂
  have hφ : LocallyIntegrable φ μ := ψ.contDiff_normed (n := 0) |>.continuous.locallyIntegrable
  have hs : HasCompactSupport g := by
    refine (ψ.hasCompactSupport_normed (μ := μ)).isCompact.add hc.isCompact |>.of_isClosed_subset
      (isClosed_tsupport _) ?_
    apply closure_minimal _ ((ψ.hasCompactSupport_normed (μ := μ)).isCompact.add hc.isCompact).isClosed
    exact (support_convolution_subset _).trans
      (add_subset_add (subset_closure) (subset_closure))
  have hg : ContDiff ℝ ∞ g :=
    ψ.hasCompactSupport_normed.contDiff_convolution_left _ ψ.contDiff_normed
      (hf.continuous.locallyIntegrable (μ := μ))
  have he₁ : fderiv ℝ g = g₁ := by
    funext x
    have H := (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hφ
      (hf.of_le (by norm_num)) x).fderiv
    rwa [precompR_lsmul] at H
  have he₂ : fderiv ℝ g₁ = g₂ := by
    funext x
    have H := (hc₁.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hφ hf₁ x).fderiv
    rwa [precompR_lsmul] at H
  refine ⟨g, hg, hs, fun x => ?_⟩
  rw [he₁, he₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact ψ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy =>
      (h₀ ((mem_ball.mp hy).trans_le (min_le_left _ _))).le
  · rw [← dist_eq_norm]
    exact ψ.dist_normed_convolution_le hf₁.continuous.aestronglyMeasurable fun y hy =>
      (h₁ ((mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  · rw [← dist_eq_norm]
    exact ψ.dist_normed_convolution_le (hf₁.continuous_fderiv one_ne_zero).aestronglyMeasurable fun y hy =>
      (h₂ ((mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le

end Phi44.Proofs.Generator
