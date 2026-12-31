module

public import SigmaModel.Proofs.Del.Assembled.Closed.DelReverseBias
public import SigmaModel.Proofs.Del.PairedReverse.Proof
public import SigmaModel.Proofs.Del.ReverseDensity.Proof
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel

/-! `DelPairedReverse.Stmt`: the inputs of `DelPairedReverse.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelPairedReverse.Stmt` without open inputs. -/
theorem DelPairedReverse.proof : DelPairedReverse.Stmt :=
  DelPairedReverse.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryObservationKernel.proof
    SigmaModel.DelReverseDensity.proof
    SigmaModel.DelReverseBias.proof

end SigmaModel
