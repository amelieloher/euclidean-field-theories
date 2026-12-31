module

public import SigmaModel.Proofs.Cal.ScalarMoments.Closed.CalScalarMoments
public import SigmaModel.Proofs.Cal.TestsLimit.Closed.CalTestsLimit
public import SigmaModel.Proofs.Cal.TestsLocal.Closed.CalTestsLocal
public import SigmaModel.Proofs.Tilt.RectangleLocal.Closed.TiltRectangleLocalization
public import SigmaModel.Proofs.Tilt.RectangleMoments.Proof

/-! `TiltRectangleMoments.Stmt`: the inputs of `TiltRectangleMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltRectangleMoments.Stmt` without open inputs. -/
theorem TiltRectangleMoments.proof : TiltRectangleMoments.Stmt :=
  TiltRectangleMoments.proof_of
    SigmaModel.TiltRectangleLocalization.proof
    SigmaModel.CalTestsLimit.proof
    SigmaModel.CalTestsLocal.proof
    SigmaModel.CalScalarMoments.proof

end SigmaModel
