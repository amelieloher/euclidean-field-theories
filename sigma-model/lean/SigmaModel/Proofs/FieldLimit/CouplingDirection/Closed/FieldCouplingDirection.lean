module

public import SigmaModel.Proofs.FieldLimit.CouplingDirection.Proof
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Closed.FieldValueAnchor
public import SigmaModel.Proofs.FieldLimit.ValueApprox.Closed.FieldValueApprox
public import SigmaModel.Proofs.FieldLimit.ValueGamma.Closed.FieldValueGamma

/-! `FieldCouplingDirection.Stmt`: the inputs of `FieldCouplingDirection.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldCouplingDirection.Stmt` without open inputs. -/
theorem FieldCouplingDirection.proof : FieldCouplingDirection.Stmt :=
  FieldCouplingDirection.proof_of
    SigmaModel.FieldValueApprox.proof
    SigmaModel.FieldValueAnchor.proof
    SigmaModel.FieldValueGamma.proof

end SigmaModel
