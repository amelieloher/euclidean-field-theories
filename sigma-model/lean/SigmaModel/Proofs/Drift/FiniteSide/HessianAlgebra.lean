module

public import SigmaModel.Proofs.Drift.FiniteSide.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Splitting the angle Hessian in `DriftFiniteSide`

L2664–L2666 separates the kinetic, polynomial and smooth terms of
the potential near alignment.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem angleHessian_eventuallyEq {f g : E → ℝ} (he : f =ᶠ[𝓝 0] g) :
    angleHessian f = angleHessian g := he.fderiv.fderiv_eq

theorem angleHessian_sum {I : Type*} (S : Finset I) {f : I → E → ℝ}
    (hf : ∀ i ∈ S, ContDiffAt ℝ 2 (f i) 0) (u v : E) :
    angleHessian (fun x => ∑ i ∈ S, f i x) u v = ∑ i ∈ S, angleHessian (f i) u v := by
  have he := congrArg (fun A : E [×2]→L[ℝ] ℝ => A ![u, v]) (iteratedFDeriv_fun_sum_apply hf)
  simpa only [sum_apply, iteratedFDeriv_two_apply, angleHessian,
    Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem angleHessian_scale {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (c : ℝ) (u v : E) :
    angleHessian (fun x => c * f x) u v = c * angleHessian f u v := by
  have he := congrArg (fun A : E [×2]→L[ℝ] ℝ => A ![u, v])
    (iteratedFDeriv_const_smul_apply' (a := c) hf)
  simpa only [smul_eq_mul, smul_apply, iteratedFDeriv_two_apply, angleHessian,
    Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem angleHessian_add {f g : E → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (u v : E) :
    angleHessian (fun x => f x + g x) u v = angleHessian f u v + angleHessian g u v := by
  change angleHessian (f + g) u v = _
  have he := congrArg (fun A : E [×2]→L[ℝ] ℝ => A ![u, v]) (iteratedFDeriv_add_apply hf hg)
  simpa only [add_apply, iteratedFDeriv_two_apply, angleHessian,
    Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem angleHessian_sub {f g : E → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (u v : E) :
    angleHessian (fun x => f x - g x) u v = angleHessian f u v - angleHessian g u v := by
  change angleHessian (f - g) u v = _
  have he := congrArg (fun A : E [×2]→L[ℝ] ℝ => A ![u, v]) (iteratedFDeriv_sub_apply hf hg)
  simpa only [sub_apply, iteratedFDeriv_two_apply, angleHessian,
    Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem angleHessian_constant (c : ℝ) (u v : E) :
    angleHessian (fun _ : E => c) u v = 0 := by
  unfold angleHessian
  simp

end SigmaModel.DriftFiniteSide
