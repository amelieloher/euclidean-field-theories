module

public import SigmaModel.Proofs.Count.RuleRestores.Holomorphic
public import SigmaModel.Proofs.Step.RestoredDisk.Closed.RestoredDisk

/-! `CountRuleHolomorphic.Stmt`: the inputs of `CountRuleHolomorphic.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRuleHolomorphic.Stmt` without open inputs. -/
theorem CountRuleHolomorphic.proof : CountRuleHolomorphic.Stmt :=
  CountRuleHolomorphic.proof_of
    SigmaModel.RestoredDisk.proof

end SigmaModel
