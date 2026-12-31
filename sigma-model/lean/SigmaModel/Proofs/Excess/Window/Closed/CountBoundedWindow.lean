module

public import SigmaModel.Proofs.Excess.Window.Bounded
public import SigmaModel.Proofs.Loc.PressureShape.Closed.LocSquareExcess

/-! `CountBoundedWindow.Stmt`: the inputs of `CountBoundedWindow.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountBoundedWindow.Stmt` without open inputs. -/
theorem CountBoundedWindow.proof : CountBoundedWindow.Stmt :=
  CountBoundedWindow.proof_of
    SigmaModel.LocSquareExcess.proof

end SigmaModel
