module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8a.StepA.GaussianMoment
import Phi44.Proofs.S8a.StepA.JetGrowth
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Integrability of the Hessian at trial stiffnesses

An exponential growth bound on the third derivative gives a bound for
the difference of the Hessian from its value at the zero field. This
suffices for the Hessian domain in the fitted equation.
-/

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r A : ℝ} {H : TorusField N → ℝ}

/-- The Hessian is integrable under every Gaussian reference if the third
jet has the growing envelope bound. -/
public theorem stepA_refHessian_integrable (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hH : ContDiff ℝ 3 H) (h₃ : DerivBound r 3 H A) (xs : Fin 2 → TorusSite N) :
    Integrable (fun φ => derivEntry 2 H φ xs) (refLaw b m N ν t) := by
  let μ := refLaw b m N ν t
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite N => ℝ)
  have : IsGaussian μ := by
    change IsGaussian ((multivariateGaussian 0 (refCov b m N ν t)).map e)
    infer_instance
  let G := iteratedFDeriv ℝ 2 H
  let B : ℝ := (Fintype.card (Fin 3 → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD (φ : TorusField N) : ‖fderiv ℝ G φ‖ ≤ B * Real.exp ‖φ‖ := by
    rw [show G = iteratedFDeriv ℝ 2 H from rfl, norm_fderiv_iteratedFDeriv]
    exact stepA_derivBound_norm hr hA h₃ φ
  have hG : Differentiable ℝ G := hH.differentiable_iteratedFDeriv (by norm_num)
  let q : Fin 2 → TorusField N := fun i => Pi.single (xs i) 1
  have hq : ∏ i, ‖q i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => by simp [q, Pi.norm_single])
  have hFn : Continuous (fun φ => derivEntry 2 H φ xs) :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ q).continuous.comp hG.continuous
  refine stepA_integrable_of_polyExp μ hFn (B := ‖G 0‖ + B) (a := 1) (by positivity) 1 fun φ => ?_
  have hsub : ‖G φ - G 0‖ ≤ (B * Real.exp ‖φ‖) * ‖φ‖ := by
    let S := Metric.closedBall (0 : TorusField N) ‖φ‖
    have hh := (convex_closedBall (0 : TorusField N) ‖φ‖).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hG x)
      (fun x (hx : x ∈ S) => (hD x).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx)) hB))
      (x := (0 : TorusField N)) (y := φ)
      (Metric.mem_closedBall_self (norm_nonneg φ)) (Metric.mem_closedBall.mpr (by simp))
    simpa only [sub_zero] using hh
  calc
    ‖derivEntry 2 H φ xs‖ = ‖G φ q‖ := rfl
    _ ≤ ‖G φ‖ := ((G φ).le_opNorm q).trans
      (mul_le_of_le_one_right (norm_nonneg _) hq)
    _ ≤ ‖G 0‖ + (B * Real.exp ‖φ‖) * ‖φ‖ := by
      rw [← sub_add_cancel (G φ) (G 0)]
      exact (norm_add_le _ _).trans (by linarith only [hsub])
    _ ≤ (‖G 0‖ + B) * (1 + ‖φ‖)^1 * Real.exp (1 * ‖φ‖) := by
      have h₁ := mul_le_mul_of_nonneg_left (Real.one_le_exp (norm_nonneg φ)) (norm_nonneg (G 0))
      have h₂ : 0 ≤ ‖G 0‖ * ‖φ‖ * Real.exp ‖φ‖ := by positivity
      have h₃' : 0 ≤ B * Real.exp ‖φ‖ := by positivity
      rw [pow_one, one_mul]
      nlinarith only [h₁, h₂, h₃']

end Phi44.Proofs
