module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth approximation in the first derivative norm, for P2:L4944
A compactly supported `C¹` function can be approximated uniformly together with its
Fréchet derivative by convolution with a single smooth approximate identity.
-/

public section

open scoped Convolution
open ContinuousLinearMap MeasureTheory Metric

namespace SigmaModel.CalCancelContraction

theorem exists_smooth_firstDerivative_approximation {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → E, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, ‖g x - f x‖ ≤ ε) ∧ ∀ x, ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε := by
  borelize X
  let μ : Measure X := Measure.addHaar
  have hd := hf.continuous_fderiv one_ne_zero
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hf.continuous) ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    Metric.uniformContinuous_iff.mp ((hc.fderiv ℝ).uniformContinuous_of_continuous hd) ε hε
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let φ : ContDiffBump (0 : X) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  refine ⟨g, φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hf.continuous.locallyIntegrable, ?_, ?_⟩
  · intro x
    rw [← dist_eq_norm]
    exact φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy =>
      (h₁ ((mem_ball.1 hy).trans_le (min_le_left _ _))).le
  · intro x
    have he : fderiv ℝ g x =
        (φ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
      have h := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ (E := E))
        ((φ.continuous_normed (μ := μ)).locallyIntegrable (μ := μ)) hf x
      exact h.fderiv
    rw [he, ← dist_eq_norm]
    exact φ.dist_normed_convolution_le hd.aestronglyMeasurable fun y hy =>
      (h₂ ((mem_ball.1 hy).trans_le (min_le_right _ _))).le

end SigmaModel.CalCancelContraction
