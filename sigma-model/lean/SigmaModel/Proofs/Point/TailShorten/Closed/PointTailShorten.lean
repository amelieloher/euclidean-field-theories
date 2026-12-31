module

public import SigmaModel.Proofs.Point.TailShorten.Proof
public import SigmaModel.Proofs.Point.TailSpectrum.Closed.PointTailSpectrum

/-! `PointTailShorten.Stmt`: the inputs of `PointTailShorten.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointTailShorten.Stmt` without open inputs. -/
theorem PointTailShorten.proof : PointTailShorten.Stmt :=
  PointTailShorten.proof_of
    SigmaModel.PointTailSpectrum.proof

end SigmaModel
