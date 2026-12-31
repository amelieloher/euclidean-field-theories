module

public import SigmaModel.Proofs.Excess.Window.Closed.CountWindow
public import SigmaModel.Proofs.FieldLimit.Scale.Transfer

/-! `FieldTransfer.Stmt`: the inputs of `FieldTransfer.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldTransfer.Stmt` without open inputs. -/
theorem FieldTransfer.proof : FieldTransfer.Stmt :=
  FieldTransfer.proof_of
    SigmaModel.CountWindow.proof

end SigmaModel
