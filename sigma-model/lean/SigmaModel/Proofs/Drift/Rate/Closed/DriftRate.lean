module

public import SigmaModel.Proofs.Drift.FiniteTotal.Proof
public import SigmaModel.Proofs.Drift.MapContraction.Closed.DriftMapContraction
public import SigmaModel.Proofs.Drift.MapMatching.Closed.DriftFormalMap
public import SigmaModel.Proofs.Drift.Rate.DriftRate

/-! `DriftRate.Stmt`: the inputs of `DriftRate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftRate.Stmt` without open inputs. -/
theorem DriftRate.proof : DriftRate.Stmt :=
  DriftRate.proof_of
    SigmaModel.DriftFormalMap.proof
    SigmaModel.DriftMapContraction.proof
    SigmaModel.DriftFinite.proof

end SigmaModel
