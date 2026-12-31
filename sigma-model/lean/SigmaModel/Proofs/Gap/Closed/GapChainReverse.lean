module

public import SigmaModel.Proofs.Gap.ChainReverse
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel

/-! `GapChainReverse.Stmt`: the inputs of `GapChainReverse.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapChainReverse.Stmt` without open inputs. -/
theorem GapChainReverse.proof : GapChainReverse.Stmt :=
  GapChainReverse.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryObservationKernel.proof

end SigmaModel
