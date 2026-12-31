module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Hessian identities for `DriftFiniteSide`

The scalar mixed derivatives in L332–L337 are entries of the angle Hessian.
L2304–L2308 uses its symmetry and its vanishing on constant directions.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The angle Hessian at alignment. -/
@[expose] noncomputable def angleHessian (f : E → ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) 0

/-- Restricting the inner derivative to a line inserts its direction in the first derivative. -/
theorem deriv_along_line {f : E → ℝ} {x v : E} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv

/-- The mixed two-parameter test is evaluation of the Hessian on the two directions. -/
theorem mixed_deriv_eq_angleHessian {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u v : E) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => f (s • u + t • v)) 0) 0 =
      angleHessian f u v := by
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ f (s • u) := by
    have hline : Continuous fun s : ℝ => s • u := continuous_id.smul continuous_const
    have hcont : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using hline.continuousAt.tendsto (x := (0 : ℝ))
    exact hcont.eventually ((hf.eventually (by norm_num)).mono fun _ hs =>
      hs.differentiableAt (by norm_num))
  have heq : (fun s : ℝ => deriv (fun t : ℝ => f (s • u + t • v)) 0) =ᶠ[𝓝 0]
      fun s => fderiv ℝ f (s • u) v :=
    hnear.mono fun s hs => deriv_along_line (v := v) hs
  have hd : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let eval : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hd' : HasFDerivAt (fun x => fderiv ℝ f x v) (eval.comp (angleHessian f)) 0 :=
    eval.hasFDerivAt.comp 0 hd.hasFDerivAt
  rw [heq.deriv_eq]
  have hline : deriv (fun s : ℝ => fderiv ℝ f ((0 : E) + s • u) v) 0 =
      eval.comp (angleHessian f) u :=
    (deriv_along_line (v := u) hd'.differentiableAt).trans
      (congrArg (fun A : E →L[ℝ] ℝ => A u) hd'.fderiv)
  simpa only [zero_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, eval] using hline

/-- Smoothness at alignment gives symmetry of the angle Hessian. -/
theorem angleHessian_swap {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u v : E) :
    angleHessian f u v = angleHessian f v u :=
  hf.isSymmSndFDerivAt (by norm_num) u v

/-- The affine test along a line evaluates the Hessian twice on its slope. -/
theorem iteratedDeriv_line_eq_angleHessian {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u : E) :
    iteratedDeriv 2 (fun t : ℝ => f (t • u)) 0 = angleHessian f u u := by
  have hsm : Continuous fun s : ℝ => s • u := continuous_id.smul continuous_const
  have ht : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hsm.continuousAt.tendsto (x := (0 : ℝ))
  have hd : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ f (s • u) :=
    ht.eventually ((hf.eventually (by norm_num)).mono fun _ hs =>
      hs.differentiableAt (by norm_num))
  have heq : (fun s : ℝ => deriv (fun t : ℝ => f (s • u + t • u)) 0) =ᶠ[𝓝 0]
      (fun s : ℝ => deriv (fun t : ℝ => f (t • u)) s) := by
    filter_upwards [hd] with s hs
    rw [deriv_along_line hs]
    symm
    exact (hs.hasFDerivAt.comp_hasDerivAt_of_eq s
      (by simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const u) rfl).deriv
  rw [show iteratedDeriv 2 (fun t : ℝ => f (t • u)) 0 =
      deriv (fun s : ℝ => deriv (fun t : ℝ => f (t • u)) s) 0 by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]]
  rw [← heq.deriv_eq]
  exact mixed_deriv_eq_angleHessian hf u u

/-- An exact invariance along a direction gives a zero row of the Hessian. -/
theorem angleHessian_eq_zero_of_shift {f : E → ℝ} {u v : E}
    (hf : ContDiffAt ℝ 2 f 0) (hshift : ∀ x (t : ℝ), f (x + t • v) = f x) :
    angleHessian f u v = 0 := by
  rw [← mixed_deriv_eq_angleHessian hf u v]
  simp only [hshift, deriv_const]

end SigmaModel.DriftFiniteSide
