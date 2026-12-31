module

public import SigmaModel.Proofs.Tilt.Assembled.TiltMoments
public import SigmaModel.Proofs.Tilt.DegreeDescent.Closed.TiltDegreeDescent

/-! `TiltMoments.Stmt`: the inputs of `TiltMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltMoments.Stmt` without open inputs. -/
theorem TiltMoments.proof : TiltMoments.Stmt :=
  TiltMoments.proof_of
    SigmaModel.TiltDegreeDescent.proof

end SigmaModel
