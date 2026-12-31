module

public import SigmaModel.Statements.FieldLimit.Assembly
public import SigmaModel.Proofs.Field.Anchor.Nonzero
public import SigmaModel.Proofs.Field.Laws.SpinPaths
public import SigmaModel.Proofs.Field.Paths.CutoffPaths

/-! # FieldSobolevRate (p.field.rate, L8243–L8249, L8280–L8306)

Assemble the cutoff path coupling with the anchored spin and limit versions.
-/

public section

namespace SigmaModel

theorem FieldSobolevRate.proof_of (fourier : FieldSobolevPathCoupling.Stmt)
    (profiles : FieldProfileRate.Stmt) (modes : FieldFourierCutoff.Stmt)
    (bound : FieldSpinSobolevBound.Stmt) (inc : FieldIncrements.Stmt)
    (vals : FieldIncrementValues.Stmt) : FieldSobolevRate.Stmt :=
  fieldSobolevRate_of fourier profiles modes bound inc vals FieldAnchorNonzero.proof
    FieldSpinPaths.proof FieldCutoffPaths.proof

end SigmaModel
