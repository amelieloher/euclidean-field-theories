module

public import SigmaModel.Proofs.Point.Tail.Assembly
public import SigmaModel.Proofs.Point.TailLine.Closed.PointTailLine
public import SigmaModel.Proofs.Point.TailShorten.Closed.PointTailShorten

/-! `PointTail.Stmt`: the inputs of `PointTail.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointTail.Stmt` without open inputs. -/
theorem PointTail.proof : PointTail.Stmt :=
  PointTail.proof_of
    SigmaModel.PointTailShorten.proof
    SigmaModel.PointTailLine.proof

end SigmaModel
