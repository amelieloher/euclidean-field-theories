module

public import SigmaModel.Proofs.Drift.FiniteDeterminant.Determinant
public import SigmaModel.Proofs.Drift.FiniteDeterminant.Normalizer

/-!
# DriftFiniteDeterminant

Paper L2225–2229 and L2238–2244. Combine the one-spin expansion
and the winding bounds for the first two log determinant coefficients.
-/

public section

namespace SigmaModel

theorem DriftFiniteDeterminant.proof_of (hCov : Covariance.Stmt) :
    DriftFiniteDeterminant.Stmt := by
  constructor
  · intro d _
    exact DriftFiniteDet.normalizer_expansion d
  · intro d _ φ hφ F
    refine ⟨1, one_pos, fun h hh _ => ⟨8, le_rfl, ?_⟩⟩
    intro L _ hL _ B hB
    exact DriftFiniteDet.determinant_area hCov d φ hφ F h hh L hL B hB

end SigmaModel
