module

public import SigmaModel.Defs.Geom.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiating a coordinate force (P2:L1053)

An order-k derivative of a component of a scalar energy gradient is its
order-(k+1) derivative with the force direction inserted.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

noncomputable section

variable {E X : Type*} [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordinateForce_smooth (W : E → ℝ) (d : X → E) {u : E}
    (hW : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W u) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun v i => fderiv ℝ W v (d i)) u := by
  apply contDiffAt_pi.mpr
  intro i
  exact ((ContinuousLinearMap.apply ℝ ℝ (d i)).contDiff.contDiffAt).comp u
    (hW.fderiv_right (by simp))

theorem coordinateForce_deriv (W : E → ℝ) (d : X → E) {u : E}
    (hW : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W u)
    (k : ℕ) (v : Fin k → E) (i : X) :
    iteratedFDeriv ℝ k (fun w j => fderiv ℝ W w (d j)) u v i =
      iteratedFDeriv ℝ (k + 1) W u (Fin.snoc v (d i)) := by
  have hF := coordinateForce_smooth W d hW
  have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) i).iteratedFDeriv_comp_left
    hF (i := k) (by simp)
  have he' := (ContinuousLinearMap.apply ℝ ℝ (d i)).iteratedFDeriv_comp_left
    (hW.fderiv_right (m := (⊤ : ℕ∞)) (by simp)) (i := k) (by simp)
  have h := congrArg (fun m => m v) he
  have h' := congrArg (fun m => m v) he'
  change iteratedFDeriv ℝ k (fun w => fderiv ℝ W w (d i)) u v =
    iteratedFDeriv ℝ k (fun w j => fderiv ℝ W w (d j)) u v i at h
  change iteratedFDeriv ℝ k (fun w => fderiv ℝ W w (d i)) u v =
    (iteratedFDeriv ℝ k (fderiv ℝ W) u v) (d i) at h'
  rw [← h, h', iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]

end

end SigmaModel.CompactMinimumTools
