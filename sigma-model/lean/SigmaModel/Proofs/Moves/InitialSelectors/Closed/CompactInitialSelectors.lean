module

public import SigmaModel.Proofs.Moves.InitialSelectors.Proof
public import SigmaModel.Proofs.Moves.InitialFlow.Proof

/-! `CompactInitialSelectors`, P2:L1583–1604 and L1708–1769, closed over the flow tests. -/

public section

namespace SigmaModel

theorem CompactInitialSelectors.proof : CompactInitialSelectors.Stmt :=
  CompactInitialSelectors.proof_of CompactInitialFlowTests.proof

end SigmaModel
