module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Proof
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Proof

/-! `FieldDyadicDrift.Stmt`: the inputs of `FieldDyadicDrift.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldDyadicDrift.Stmt` without open inputs. -/
theorem FieldDyadicDrift.proof : FieldDyadicDrift.Stmt :=
  FieldDyadicDrift.proof_of
    SigmaModel.FieldLiftLocal.proof

end SigmaModel
