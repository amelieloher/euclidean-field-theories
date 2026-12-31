module

public import SigmaModel.Proofs.Cal.TestsLocal.Closed.CalTestsLocal
public import SigmaModel.Proofs.Tilt.RectangleLocal.Proof

/-! `TiltRectangleLocalization.Stmt`: the inputs of `TiltRectangleLocalization.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltRectangleLocalization.Stmt` without open inputs. -/
theorem TiltRectangleLocalization.proof : TiltRectangleLocalization.Stmt :=
  TiltRectangleLocalization.proof_of
    SigmaModel.CalTestsLocal.proof

end SigmaModel
