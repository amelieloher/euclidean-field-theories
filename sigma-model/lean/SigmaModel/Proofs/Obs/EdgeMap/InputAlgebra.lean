module

public import SigmaModel.Proofs.Obs.EdgeMap.Data
public import SigmaModel.Proofs.Obs.EdgeMap.Bounds
public import SigmaModel.Proofs.Obs.EdgeMap.Residual
public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure

/-! Absolute convergence and algebra for the residual (L960–L963). -/

public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

theorem lift_abs {β : EdgeCoef} {a M : ℝ} (ha : 0 ≤ a) (h : β.DistLe 0 a M) :
    AbsBound (edgeKer β) :=
  AbsBound.of_weighted ha (fun _ _ => Real.sqrt_nonneg _) (lift_kernel_bound h)

theorem Input.pred_abs (H : Input A F c B) : AbsBound (H.g.pred H.C) := by
  rw [pred_eq H.grid.lawful]
  exact ((cov_abs H.cov).mul (avg_abs H.grid).transpose).2

theorem Input.fine_assoc (H : Input A F c B) (hc : 0 ≤ c) :
    H.fine = kerMul (kerMul (edgeKer H.β) (gradKer unitStep)) (H.g.pred H.C) := by
  exact (kerMul_assoc (lift_abs hc H.lift.bound) ObsTorus.grad_abs H.pred_abs).symm

theorem Input.residual_div (H : Input A F c B) (hc : 0 ≤ c) (x Y : Lattice) :
    H.residual (x - unitStep 0,0) Y - H.residual (x,0) Y +
      H.residual (x - unitStep 1,1) Y - H.residual (x,1) Y = 0 := by
  have h := residual_divergence H.grid H.form H.cov H.lift H.lift'
    (lift_abs hc H.lift.bound) (lift_abs hc H.lift'.bound) (preMap_abs H.grid)
    (preMap_identity H.g) x Y
  simpa only [Input.residual, Input.coarse, H.fine_assoc hc] using h

/-- Absolute bounds supply a uniform entry bound. -/
theorem abs_bound_uniform {X Y : Type} {K : X → Y → ℝ} (h : AbsBound K) :
    ∃ M : ℝ, ∀ x y, |K x y| ≤ M := by
  obtain ⟨r,s,_,_,h⟩ := h
  refine ⟨r, fun x y => ?_⟩
  simpa only [mul_zero, Real.exp_zero, mul_one] using pointwise_of_kernelLe h x y

theorem Input.grad_pred_abs (H : Input A F c B) :
    AbsBound (kerMul (gradKer unitStep) (H.g.pred H.C)) :=
  (ObsTorus.grad_abs.mul H.pred_abs).2

end SigmaModel.ObsEdgeMap
