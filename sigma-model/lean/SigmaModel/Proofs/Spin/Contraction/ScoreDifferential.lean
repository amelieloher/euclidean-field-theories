module

public import SigmaModel.Proofs.Spin.Contraction.Density
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The translated score of the output law

L3338–L3341 and L3456. Translating by the prediction row adds its
input velocity to the derivative of the joint reduced potential.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory

/-- Moving an affine Gaussian sample costs at most one power of the sample norm. -/
theorem affine_sample_fderiv_bound {V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : V → X →L[ℝ] Y) (d : V → Y) (v : V) (z : X)
    (hA : DifferentiableAt ℝ A v) (hd : DifferentiableAt ℝ d v)
    {C D : ℝ} (hC : ‖fderiv ℝ A v‖ ≤ C) (hD : ‖fderiv ℝ d v‖ ≤ D) :
    ‖fderiv ℝ (fun x => A x z + d x) v‖ ≤ C * ‖z‖ + D := by
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y z
  have h : HasFDerivAt (fun x => A x z + d x)
      (ev.comp (fderiv ℝ A v) + fderiv ℝ d v) v :=
    (ev.hasFDerivAt.comp v hA.hasFDerivAt).add hd.hasFDerivAt
  rw [h.fderiv]
  have h₀ : 0 ≤ C := (norm_nonneg (fderiv ℝ A v)).trans hC
  have h₁ : 0 ≤ D := (norm_nonneg (fderiv ℝ d v)).trans hD
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖(fderiv ℝ A v w) z + fderiv ℝ d v w‖ ≤ (C * ‖z‖ + D) * ‖w‖
  refine (norm_add_le _ _).trans ?_
  have he : ‖(fderiv ℝ A v w) z‖ ≤ (C * ‖w‖) * ‖z‖ :=
    ((fderiv ℝ A v w).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (((fderiv ℝ A v).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (norm_nonneg _))
  have he' := ((fderiv ℝ d v).le_opNorm w).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  exact (add_le_add he he').trans_eq (by ring)

end SigmaModel.SpinContraction
