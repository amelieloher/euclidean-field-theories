module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalFailurePaths
public import SigmaModel.Proofs.Cal.ForwardStage.Proof
public import SigmaModel.Proofs.Cal.OmissionMass.Proof
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof

/-! `CalForwardStage.Stmt`: the inputs of `CalForwardStage.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalForwardStage.Stmt` without open inputs. -/
theorem CalForwardStage.proof : CalForwardStage.Stmt :=
  CalForwardStage.proof_of
    SigmaModel.CalOmissionMass.proof
    SigmaModel.CalFailurePaths.proof
    SigmaModel.CalSamplingLaw.proof

end SigmaModel
