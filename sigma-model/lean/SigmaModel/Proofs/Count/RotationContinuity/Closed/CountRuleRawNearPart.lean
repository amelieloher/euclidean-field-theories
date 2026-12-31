module

public import SigmaModel.Proofs.Count.RawKept.Closed.CountRuleRawKeptNear
public import SigmaModel.Proofs.Count.RotationContinuity.RawNearPart

/-! `CountRuleRawNearPart.Stmt`: the inputs of `CountRuleRawNearPart.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRuleRawNearPart.Stmt` without open inputs. -/
theorem CountRuleRawNearPart.proof : CountRuleRawNearPart.Stmt :=
  CountRuleRawNearPart.proof_of
    SigmaModel.CountRuleRawKeptNear.proof

end SigmaModel
