module

public import SigmaModel.Proofs.Hist.Areas.RuleAreas
public import SigmaModel.Proofs.Hist.Data.Observation
public import SigmaModel.Proofs.Hist.ObservationTests.Proof
public import SigmaModel.Proofs.Hist.Smooth.Rule

/-! `HistoryObservationData.Stmt`: the inputs of `HistoryObservationData.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryObservationData.Stmt` without open inputs. -/
theorem HistoryObservationData.proof : HistoryObservationData.Stmt :=
  HistoryObservationData.proof_of
    SigmaModel.HistoryRuleAreas.proof
    SigmaModel.HistoryRuleSmooth.proof
    SigmaModel.HistoryObservationTests.proof

end SigmaModel
