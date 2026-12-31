module

public import SigmaModel.Proofs.Stiff.ChainConditional

/-! The registered name of `chainConditional_of`. -/

public section

namespace SigmaModel

theorem ChainConditional.proof_of
    (h0 : HistoryLogDecay.Stmt)
    (h1 : HistoryLogAgreement.Stmt)
    (h2 : HistoryNormalisation.Stmt)
    (h3 : HistoryPartitionSmooth.Stmt)
    (h4 : HistoryRotation.Stmt) :
    ChainConditional.Stmt :=
  chainConditional_of
    h0 h1 h2 h3 h4

end SigmaModel
