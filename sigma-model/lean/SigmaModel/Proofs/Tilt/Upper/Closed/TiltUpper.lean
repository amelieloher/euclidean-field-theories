module

public import SigmaModel.Proofs.Cal.ScalarMoments.Closed.CalScalarMoments
public import SigmaModel.Proofs.Tilt.MicroscopicUpper.Closed.TiltMicroscopicUpper
public import SigmaModel.Proofs.Tilt.Upper.Proof

/-! `TiltUpper.Stmt`: the inputs of `TiltUpper.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltUpper.Stmt` without open inputs. -/
theorem TiltUpper.proof : TiltUpper.Stmt :=
  TiltUpper.proof_of
    SigmaModel.TiltMicroscopicUpper.proof
    SigmaModel.CalScalarMoments.proof

end SigmaModel
