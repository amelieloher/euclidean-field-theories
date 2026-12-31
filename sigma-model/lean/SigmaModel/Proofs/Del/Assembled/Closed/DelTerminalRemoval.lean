module

public import SigmaModel.Proofs.Del.Assembled.DelTerminalRemoval
public import SigmaModel.Proofs.Del.TerminalIncrements.Proof
public import SigmaModel.Proofs.Del.TerminalRemovalSum.Proof
public import SigmaModel.Proofs.Hist.PrefixOrder.Proof

/-! `DelTerminalRemoval.Stmt`: the inputs of `DelTerminalRemoval.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelTerminalRemoval.Stmt` without open inputs. -/
theorem DelTerminalRemoval.proof : DelTerminalRemoval.Stmt :=
  DelTerminalRemoval.proof_of
    SigmaModel.HistoryPrefixOrder.proof
    SigmaModel.DelTerminalIncrements.proof
    SigmaModel.DelTerminalRemovalSum.proof

end SigmaModel
