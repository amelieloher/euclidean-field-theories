module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.PathContinuity
import Phi44Eps.Proofs.Foundations.Reversible.Flow.ForcedLocal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Locality of the gradient diffusion

The path up to a time depends only on the drift along the solution up to that time.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set InnerProductSpace
open scoped Gradient NNReal

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

theorem semigroupDiffusionPath_eq_of_gradient_eq_along
    {Ψ Φ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (hΦ : ContDiff ℝ 2 Φ) {K L : ℝ}
    (hΨK : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (hΦL : ∀ x u : E, -L * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Φ x u⟫_ℝ)
    (x : E) (w : C(ℝ≥0, E)) (t : ℝ≥0)
    (he : ∀ s ∈ Icc 0 (t : ℝ), ∇ Ψ (gradientDiffusionPath Ψ hΨ K hΨK x w s.toNNReal) =
      ∇ Φ (gradientDiffusionPath Ψ hΨ K hΨK x w s.toNNReal)) :
    gradientDiffusionPath Ψ hΨ K hΨK x w t = gradientDiffusionPath Φ hΦ L hΦL x w t := by
  let X (s : ℝ) := gradientDiffusionPath Ψ hΨ K hΨK x w s.toNNReal
  let Y (s : ℝ) := gradientDiffusionPath Φ hΦ L hΦL x w s.toNNReal
  let d (s : ℝ) := X s - Y s
  let F (s : ℝ) := Real.exp (-(2 * L) * s) * ‖d s‖ ^ 2
  have hd (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      HasDerivWithinAt d (-∇ Φ (X s) + ∇ Φ (Y s)) (Icc 0 (t : ℝ)) s := by
    let W (s : ℝ) := w s.toNNReal - w 0
    have hh := (gradientDiffusionPath_sub_forcing_hasDerivWithinAt Ψ hΨ K hΨK x w hs).sub
      (gradientDiffusionPath_sub_forcing_hasDerivWithinAt Φ hΦ L hΦL x w hs)
    have hfun : d = (fun s => X s - W s) - (fun s => Y s - W s) := by
      funext s
      simp only [d, Pi.sub_apply]
      abel
    rw [hfun]
    change HasDerivWithinAt _ (-∇ Ψ (X s) - -∇ Φ (Y s)) _ _ at hh
    rwa [sub_neg_eq_add, he s hs] at hh
  have hdc : ContinuousOn d (Icc 0 (t : ℝ)) := fun s hs => (hd s hs).continuousWithinAt
  have hc : ContinuousOn F (Icc 0 (t : ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hdc.norm.pow 2)
  have hD (s : ℝ) (hs : s ∈ Ioo 0 (t : ℝ)) :
      HasDerivAt F (Real.exp (-(2 * L) * s) *
        (2 * ⟪d s, -∇ Φ (X s) + ∇ Φ (Y s)⟫_ℝ - 2 * L * ‖d s‖ ^ 2)) s := by
    have hh := ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).norm_sq
    have hp := ((hasDerivAt_id s).const_mul (-(2 * L))).exp.mul hh
    simp only [id_eq, mul_one] at hp
    convert hp using 1
    ring
  have hm : AntitoneOn F (Icc 0 (t : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 _) hc ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hD s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hD s hs).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hh := semigroupHessian_gradient_sub hΦ hΦL (X s) (Y s)
      simp only [d, inner_add_right, inner_neg_right] at *
      rw [inner_sub_right] at hh
      linarith only [hh]
  have hd₀ : d 0 = 0 := by
    dsimp only [d, X, Y]
    rw [Real.toNNReal_zero, gradientDiffusionPath_apply Ψ, gradientDiffusionPath_apply Φ]
    simp only [sub_self, add_zero, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
  have hFt := hm (left_mem_Icc.mpr t.2) (right_mem_Icc.mpr t.2) t.2
  have hF₀ : F 0 = 0 := by simp [F, hd₀]
  rw [hF₀] at hFt
  have hsq : ‖d (t : ℝ)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hFt (Real.exp_pos _)
  have heq : X (t : ℝ) = Y (t : ℝ) := sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm (by nlinarith only [hsq, norm_nonneg (d (t : ℝ))]) (norm_nonneg _)))
  simpa only [X, Y, Real.toNNReal_coe] using heq

end Phi44Eps.Proofs.Reversible.Flow
