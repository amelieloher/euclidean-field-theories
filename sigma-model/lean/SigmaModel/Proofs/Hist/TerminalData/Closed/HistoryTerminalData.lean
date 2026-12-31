module

public import SigmaModel.Proofs.Hist.Areas.RuleAreas
public import SigmaModel.Proofs.Hist.Smooth.Rule
public import SigmaModel.Proofs.Hist.TerminalData.Proof

/-! `HistoryTerminalData.Stmt`: the inputs of `HistoryTerminalData.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryTerminalData.Stmt` without open inputs. -/
theorem HistoryTerminalData.proof : HistoryTerminalData.Stmt :=
  HistoryTerminalData.proof_of
    SigmaModel.HistoryRuleAreas.proof
    SigmaModel.HistoryRuleSmooth.proof

end SigmaModel
