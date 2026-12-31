module

public import SigmaModel.Proofs.Tilt.Positive.Proof
public import SigmaModel.Proofs.Tilt.RectangleLocal.Closed.TiltRectangleLocalization
public import SigmaModel.Proofs.Tilt.RectangleMoments.Closed.TiltRectangleMoments
public import SigmaModel.Proofs.Tilt.Upper.Closed.TiltUpper

/-! `TiltPositive.Stmt`: the inputs of `TiltPositive.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltPositive.Stmt` without open inputs. -/
theorem TiltPositive.proof : TiltPositive.Stmt :=
  TiltPositive.proof_of
    SigmaModel.TiltRectangleMoments.proof
    SigmaModel.TiltRectangleLocalization.proof
    SigmaModel.TiltUpper.proof

end SigmaModel
