module

public import SigmaModel.Proofs.Point.Susceptibility.Proof
public import SigmaModel.Proofs.Point.Tail.Closed.PointTail

/-! `PointSusceptibility.Stmt`: the inputs of `PointSusceptibility.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointSusceptibility.Stmt` without open inputs. -/
theorem PointSusceptibility.proof : PointSusceptibility.Stmt :=
  PointSusceptibility.proof_of
    SigmaModel.PointTail.proof

end SigmaModel
