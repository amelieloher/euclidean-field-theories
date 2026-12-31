module

public import SigmaModel.Proofs.Drift.MapRegularity.Proof
public import SigmaModel.Proofs.Drift.PlaneMap.Proof
public import SigmaModel.Proofs.Drift.Schur.Proof

/-! `DriftPlaneMap.Stmt`: the inputs of `DriftPlaneMap.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftPlaneMap.Stmt` without open inputs. -/
theorem DriftPlaneMap.proof : DriftPlaneMap.Stmt :=
  DriftPlaneMap.proof_of
    SigmaModel.DriftSchurBounds.proof
    SigmaModel.DriftMapRegularity.proof

end SigmaModel
