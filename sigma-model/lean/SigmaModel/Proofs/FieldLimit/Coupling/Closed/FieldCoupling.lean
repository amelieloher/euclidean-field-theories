module

public import SigmaModel.Proofs.FieldLimit.Coupling.Proof
public import SigmaModel.Proofs.FieldLimit.CouplingDirection.Closed.FieldCouplingDirection
public import SigmaModel.Proofs.FieldLimit.Drift.Closed.FieldDrift
public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Proof
public import SigmaModel.Proofs.FieldLimit.MeshTerminal.Proof
public import SigmaModel.Proofs.FieldLimit.Scale.Scale
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Closed.FieldValueAnchor
public import SigmaModel.Proofs.FieldLimit.ValueApprox.Closed.FieldValueApprox
public import SigmaModel.Proofs.FieldLimit.ValueGamma.Closed.FieldValueGamma

/-! `FieldCoupling.Stmt`: the inputs of `FieldCoupling.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldCoupling.Stmt` without open inputs. -/
theorem FieldCoupling.proof : FieldCoupling.Stmt :=
  FieldCoupling.proof_of
    SigmaModel.FieldScale.proof
    SigmaModel.FieldValueApprox.proof
    SigmaModel.FieldValueAnchor.proof
    SigmaModel.FieldValueGamma.proof
    SigmaModel.FieldDrift.proof
    SigmaModel.FieldCouplingDirection.proof
    SigmaModel.FieldMeshTerminal.proof
    SigmaModel.FieldMeshCovariance.proof

end SigmaModel
