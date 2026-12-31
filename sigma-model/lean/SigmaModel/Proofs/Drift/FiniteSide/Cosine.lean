module

public import SigmaModel.Proofs.Drift.FiniteSide.Hessian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The quadratic angle tests in `DriftFiniteSide`

L2664 uses the Hessian at alignment of the kinetic chord square.
A cosine of an angle difference has a rank-one Hessian at zero.
-/

public section

namespace SigmaModel.DriftFiniteSide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem angleHessian_cos (A : E →L[ℝ] ℝ) (u v : E) :
    angleHessian (fun x => Real.cos (A x)) u v = -(A u * A v) := by
  have hf : ContDiffAt ℝ 2 (fun x => Real.cos (A x)) 0 := by fun_prop
  rw [← mixed_deriv_eq_angleHessian hf]
  simp only [map_add, map_smul, smul_eq_mul]
  have h (s : ℝ) : deriv (fun t : ℝ => Real.cos (s * A u + t * A v)) 0 =
      -(Real.sin (s * A u) * A v) := by
    simp [neg_mul]
  simp only [h, ← neg_mul]
  have ht := ((((hasDerivAt_id (0 : ℝ)).mul_const (A u)).sin).neg.mul_const (A v))
  simpa only [id_eq, zero_mul, Real.cos_zero, one_mul, Pi.neg_apply, neg_mul] using ht.deriv

theorem angleHessian_cos_diff {G : Type*} [Fintype G] (x y : G) (u v : G → ℝ) :
    angleHessian (fun a : G → ℝ => Real.cos (a x - a y)) u v =
      -((u x - u y) * (v x - v y)) := by
  let P (z : G) : (G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj z
  exact angleHessian_cos (P x - P y) u v

end SigmaModel.DriftFiniteSide
