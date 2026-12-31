module

public import SigmaModel.Proofs.Field.RatesAssembled.Closed.FieldProfileRate
public import SigmaModel.Proofs.Field.RatesAssembled.SobolevRate
public import SigmaModel.Proofs.FieldLimit.FourierCutoff.Proof
public import SigmaModel.Proofs.FieldLimit.IncrementValues.Closed.FieldIncrementValues
public import SigmaModel.Proofs.FieldLimit.Increments.Closed.FieldIncrements
public import SigmaModel.Proofs.FieldLimit.Sobolev.Bound
public import SigmaModel.Proofs.FieldLimit.SobolevCoupling.Proof

/-! `FieldSobolevRate.Stmt`: the inputs of `FieldSobolevRate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldSobolevRate.Stmt` without open inputs. -/
theorem FieldSobolevRate.proof : FieldSobolevRate.Stmt :=
  FieldSobolevRate.proof_of
    SigmaModel.FieldSobolevPathCoupling.proof
    SigmaModel.FieldProfileRate.proof
    SigmaModel.FieldFourierCutoff.proof
    SigmaModel.FieldSpinSobolevBound.proof
    SigmaModel.FieldIncrements.proof
    SigmaModel.FieldIncrementValues.proof

end SigmaModel
