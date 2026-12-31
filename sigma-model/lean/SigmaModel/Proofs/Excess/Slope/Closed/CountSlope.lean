module

public import SigmaModel.Proofs.Count.Terminal.Closed.CountRotation
public import SigmaModel.Proofs.Excess.Slope.CountSlope
public import SigmaModel.Proofs.Excess.Window.Closed.CountBoundedWindow

/-! `CountSlope.Stmt`: the inputs of `CountSlope.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountSlope.Stmt` without open inputs. -/
theorem CountSlope.proof : CountSlope.Stmt :=
  CountSlope.proof_of
    SigmaModel.CountBoundedWindow.proof
    SigmaModel.CountRotation.proof

end SigmaModel
