module

public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure

/-!
Absolute bounds and normal equations for summable convolution kernels (L780, L815–L818).
Use these when only absolute summability of the input is available, together with the
covariance uniqueness, precision bounds and translation covariance of
`SigmaModel.Proofs.Drift.Schur.CovarianceStructure`.
The proofs adapt the sigma-model files `Drift/Schur/CovarianceStructure.lean`
and `Obs/Fold/NormalEquations.lean`.
-/

public section

namespace SigmaModel.Tools

open ObsFold
open scoped Matrix

variable {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ}
  {C : Lattice → Lattice → ℝ}

/-- Absolute row and column bounds for the prediction kernel. -/
theorem pred_abs_of_covariance (hg : g.IsRegular A) (hc : g.IsCovariance κ C) :
    AbsBound (g.pred C) := by
  rw [pred_eq hg.lawful]
  exact ((cov_abs hc).mul (avg_abs hg).transpose).2

end SigmaModel.Tools
