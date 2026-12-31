module

public import SigmaModel.Proofs.FieldLimit.DriftPatch.Proof
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Closed.FieldDyadicDrift

/-! `FieldDriftPatch.Stmt`: the inputs of `FieldDriftPatch.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldDriftPatch.Stmt` without open inputs. -/
theorem FieldDriftPatch.proof : FieldDriftPatch.Stmt :=
  FieldDriftPatch.proof_of
    SigmaModel.FieldDyadicDrift.proof

end SigmaModel
