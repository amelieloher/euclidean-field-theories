module

public import SigmaModel.Proofs.Del.Assembled.DelRegularRemoval
public import SigmaModel.Proofs.Del.StepIncrements.Proof
public import SigmaModel.Proofs.Del.StepRemovalSum.Sum
public import SigmaModel.Proofs.Hist.PrefixOrder.Proof

/-! `DelRegularRemoval.Stmt`: the inputs of `DelRegularRemoval.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelRegularRemoval.Stmt` without open inputs. -/
theorem DelRegularRemoval.proof : DelRegularRemoval.Stmt :=
  DelRegularRemoval.proof_of
    SigmaModel.HistoryPrefixOrder.proof
    SigmaModel.DelStepIncrements.proof
    SigmaModel.DelStepRemovalSum.proof

end SigmaModel
