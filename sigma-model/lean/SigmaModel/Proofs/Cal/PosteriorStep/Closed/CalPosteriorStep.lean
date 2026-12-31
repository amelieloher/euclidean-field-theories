module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalPinnedExterior
public import SigmaModel.Proofs.Cal.PinnedKernel.Proof
public import SigmaModel.Proofs.Cal.PosteriorStep.Proof
public import SigmaModel.Proofs.Cal.ResidualAgreement.Proof

/-! `CalPosteriorStep.Stmt`: the inputs of `CalPosteriorStep.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalPosteriorStep.Stmt` without open inputs. -/
theorem CalPosteriorStep.proof : CalPosteriorStep.Stmt :=
  CalPosteriorStep.proof_of
    SigmaModel.CalPinnedKernel.proof
    SigmaModel.CalPinnedExterior.proof
    SigmaModel.CalResidualAgreement.proof

end SigmaModel
