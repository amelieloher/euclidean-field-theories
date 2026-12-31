module

public import SigmaModel.Proofs.Hist.Areas.RuleAreas
public import SigmaModel.Proofs.Hist.InitialData.Proof
public import SigmaModel.Proofs.Hist.Smooth.Rule

/-! `HistoryInitialData.Stmt`: the inputs of `HistoryInitialData.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryInitialData.Stmt` without open inputs. -/
theorem HistoryInitialData.proof : HistoryInitialData.Stmt :=
  HistoryInitialData.proof_of
    SigmaModel.HistoryRuleAreas.proof
    SigmaModel.HistoryRuleSmooth.proof

end SigmaModel
