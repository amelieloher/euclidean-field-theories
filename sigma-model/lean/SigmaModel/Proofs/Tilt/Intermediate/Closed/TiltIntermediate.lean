module

public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltGrowth
public import SigmaModel.Proofs.Tilt.Intermediate.Proof
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Closed.TiltProjectedCoupling

/-! `TiltIntermediate.Stmt`: the inputs of `TiltIntermediate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltIntermediate.Stmt` without open inputs. -/
theorem TiltIntermediate.proof : TiltIntermediate.Stmt :=
  TiltIntermediate.proof_of
    SigmaModel.TiltProjectedCoupling.proof
    SigmaModel.TiltGrowth.proof

end SigmaModel
