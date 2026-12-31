module

public import SigmaModel.Proofs.Gap.ChainInitial
public import SigmaModel.Proofs.Grad.Assembled.Closed.GradInitialGradient
public import SigmaModel.Proofs.Grad.Assembled.Closed.GradInitialVariance
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-! `GapChainInitial.Stmt`: the inputs of `GapChainInitial.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapChainInitial.Stmt` without open inputs. -/
theorem GapChainInitial.proof : GapChainInitial.Stmt :=
  GapChainInitial.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.GradInitialVariance.proof
    SigmaModel.GradInitialGradient.proof

end SigmaModel
