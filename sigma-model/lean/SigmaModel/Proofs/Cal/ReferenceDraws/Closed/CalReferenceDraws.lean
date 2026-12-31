module

public import SigmaModel.Proofs.Cal.ReferenceDraws.Proof
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof
public import SigmaModel.Proofs.Cal.SamplingPosterior.Proof

/-! `CalReferenceDraws.Stmt`: the inputs of `CalReferenceDraws.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalReferenceDraws.Stmt` without open inputs. -/
theorem CalReferenceDraws.proof : CalReferenceDraws.Stmt :=
  CalReferenceDraws.proof_of
    SigmaModel.CalSamplingLaw.proof
    SigmaModel.CalSamplingPosterior.proof

end SigmaModel
