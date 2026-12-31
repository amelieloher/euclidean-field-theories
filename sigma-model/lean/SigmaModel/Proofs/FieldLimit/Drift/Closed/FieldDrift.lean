module

public import SigmaModel.Proofs.FieldLimit.Drift.Drift
public import SigmaModel.Proofs.FieldLimit.DriftPatch.Closed.FieldDriftPatch
public import SigmaModel.Proofs.FieldLimit.Scale.Closed.FieldTransfer

/-! `FieldDrift.Stmt`: the inputs of `FieldDrift.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldDrift.Stmt` without open inputs. -/
theorem FieldDrift.proof : FieldDrift.Stmt :=
  FieldDrift.proof_of
    SigmaModel.FieldDriftPatch.proof
    SigmaModel.FieldTransfer.proof

end SigmaModel
