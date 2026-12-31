module

public import SigmaModel.Proofs.Cost.Copied.Closed.CostCopiedBound
public import SigmaModel.Proofs.Cost.FixedRotation.Proof
public import SigmaModel.Proofs.Cost.Higher.Closed.CostHigherMoment
public import SigmaModel.Proofs.FormCalc.NormDual.Proof

/-! `CostFixedRotation.Stmt`: the inputs of `CostFixedRotation.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostFixedRotation.Stmt` without open inputs. -/
theorem CostFixedRotation.proof : CostFixedRotation.Stmt :=
  CostFixedRotation.proof_of
    SigmaModel.CostCopiedBound.proof
    SigmaModel.CostHigherMoment.proof
    SigmaModel.FormCalc.NormDual.proof

end SigmaModel
