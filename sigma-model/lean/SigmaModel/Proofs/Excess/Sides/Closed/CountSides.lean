module

public import SigmaModel.Proofs.Excess.RealTime.Closed.CountRect
public import SigmaModel.Proofs.Excess.Sides.CountSides

/-! `CountSides.Stmt`: the inputs of `CountSides.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountSides.Stmt` without open inputs. -/
theorem CountSides.proof : CountSides.Stmt :=
  CountSides.proof_of
    SigmaModel.CountRect.proof

end SigmaModel
