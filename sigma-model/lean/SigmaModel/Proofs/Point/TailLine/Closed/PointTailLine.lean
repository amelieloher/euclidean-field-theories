module

public import SigmaModel.Proofs.Excess.Window.Closed.CountWindow
public import SigmaModel.Proofs.Point.TailLine.Proof

/-! `PointTailLine.Stmt`: the inputs of `PointTailLine.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointTailLine.Stmt` without open inputs. -/
theorem PointTailLine.proof : PointTailLine.Stmt :=
  PointTailLine.proof_of
    SigmaModel.CountWindow.proof

end SigmaModel
