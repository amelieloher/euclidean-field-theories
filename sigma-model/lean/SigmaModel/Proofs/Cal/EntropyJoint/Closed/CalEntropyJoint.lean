module

public import SigmaModel.Proofs.Cal.EntropyJoint.Proof
public import SigmaModel.Proofs.Cal.EntropyTransfer.Closed.CalEntropyTransfer
public import SigmaModel.Proofs.Cal.TiltProjection.Proof

/-! `CalEntropyJoint.Stmt`: the inputs of `CalEntropyJoint.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalEntropyJoint.Stmt` without open inputs. -/
theorem CalEntropyJoint.proof : CalEntropyJoint.Stmt :=
  CalEntropyJoint.proof_of
    SigmaModel.CalEntropyTransfer.proof
    SigmaModel.CalTiltProjection.proof

end SigmaModel
