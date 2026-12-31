module

public import SigmaModel.Proofs.Cal.ScalarMoments.Closed.CalScalarMoments
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltMoments
public import SigmaModel.Proofs.Tilt.MomentTransport.Proof

/-! `TiltMomentTransport.Stmt`: the inputs of `TiltMomentTransport.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltMomentTransport.Stmt` without open inputs. -/
theorem TiltMomentTransport.proof : TiltMomentTransport.Stmt :=
  TiltMomentTransport.proof_of
    SigmaModel.TiltMoments.proof
    SigmaModel.CalScalarMoments.proof

end SigmaModel
