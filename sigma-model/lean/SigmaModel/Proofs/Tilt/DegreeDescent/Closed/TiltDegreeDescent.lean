module

public import SigmaModel.Proofs.Cal.ScalarMoments.Closed.CalScalarMoments
public import SigmaModel.Proofs.Tilt.DegreeDescent.Proof
public import SigmaModel.Proofs.Tilt.SeparatedTrace.Closed.TiltSeparatedTrace

/-! `TiltDegreeDescent.Stmt`: the inputs of `TiltDegreeDescent.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltDegreeDescent.Stmt` without open inputs. -/
theorem TiltDegreeDescent.proof : TiltDegreeDescent.Stmt :=
  TiltDegreeDescent.proof_of
    SigmaModel.TiltSeparatedTrace.proof
    SigmaModel.CalScalarMoments.proof

end SigmaModel
