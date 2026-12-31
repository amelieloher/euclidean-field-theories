module

public import SigmaModel.Proofs.Field.RatesAssembled.ProfileRate
public import SigmaModel.Proofs.FieldLimit.Coupling.Closed.FieldCoupling
public import SigmaModel.Proofs.FieldLimit.Increments.Closed.FieldIncrements
public import SigmaModel.Proofs.FieldLimit.PathCoupling.PathCoupling

/-! `FieldProfileRate.Stmt`: the inputs of `FieldProfileRate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldProfileRate.Stmt` without open inputs. -/
theorem FieldProfileRate.proof : FieldProfileRate.Stmt :=
  FieldProfileRate.proof_of
    SigmaModel.FieldProfilePathCoupling.proof
    SigmaModel.FieldCoupling.proof
    SigmaModel.FieldIncrements.proof

end SigmaModel
