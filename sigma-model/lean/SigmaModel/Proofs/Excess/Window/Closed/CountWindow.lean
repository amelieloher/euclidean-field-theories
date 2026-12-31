module

public import SigmaModel.Proofs.Excess.RealTime.Closed.CountRect
public import SigmaModel.Proofs.Excess.Window.Closed.CountBoundedWindow
public import SigmaModel.Proofs.Excess.Window.Window

/-! `CountWindow.Stmt`: the inputs of `CountWindow.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountWindow.Stmt` without open inputs. -/
theorem CountWindow.proof : CountWindow.Stmt :=
  CountWindow.proof_of
    SigmaModel.CountRect.proof
    SigmaModel.CountBoundedWindow.proof

end SigmaModel
