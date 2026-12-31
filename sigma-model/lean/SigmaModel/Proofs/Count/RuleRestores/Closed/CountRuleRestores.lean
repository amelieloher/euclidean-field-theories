module

public import SigmaModel.Proofs.Count.RuleRestores.Restores
public import SigmaModel.Proofs.Step.RestoredDisk.Closed.RestoredDisk

/-! `CountRuleRestores.Stmt`: the inputs of `CountRuleRestores.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRuleRestores.Stmt` without open inputs. -/
theorem CountRuleRestores.proof : CountRuleRestores.Stmt :=
  CountRuleRestores.proof_of
    SigmaModel.RestoredDisk.proof

end SigmaModel
