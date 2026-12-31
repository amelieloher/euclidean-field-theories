module

public import SigmaModel.Proofs.Hist.EndKernels.Terminal
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-! `HistoryTerminalKernel.Stmt`: the inputs of `HistoryTerminalKernel.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryTerminalKernel.Stmt` without open inputs. -/
theorem HistoryTerminalKernel.proof : HistoryTerminalKernel.Stmt :=
  HistoryTerminalKernel.proof_of
    SigmaModel.HistoryNormalisation.proof

end SigmaModel
