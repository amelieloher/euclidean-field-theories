module

public import SigmaModel.Statements.FieldLimit.Assembly
public import SigmaModel.Proofs.Field.Anchor.Nonzero
public import SigmaModel.Proofs.Field.Laws.SpinPaths
public import SigmaModel.Proofs.Field.Paths.LimitMoments
public import SigmaModel.Proofs.Field.Paths.ProfilePaths

/-! # FieldProfileRate (p.field.rate, L8251–L8257, L8266–L8278)

Assemble the finite-grid path coupling with the anchored spin and limit versions.
-/

public section

namespace SigmaModel

theorem FieldProfileRate.proof_of (grid : FieldProfilePathCoupling.Stmt)
    (coupling : FieldCoupling.Stmt) (inc : FieldIncrements.Stmt) : FieldProfileRate.Stmt :=
  fieldProfileRate_of grid coupling inc FieldLimitMoments.proof FieldAnchorNonzero.proof
    FieldSpinPaths.proof FieldProfilePaths.proof

end SigmaModel
