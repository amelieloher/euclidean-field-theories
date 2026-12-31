module

public import SigmaModel.Proofs.Count.RawKept.Closed.CountRuleRawKeptNear
public import SigmaModel.Proofs.Count.RotationContinuity.RuleNear
public import SigmaModel.Proofs.Count.TransferCover.Closed.CountTransferCover
public import SigmaModel.Proofs.Count.TransferSmooth.Smooth
public import SigmaModel.Proofs.Count.TransferSmooth.Strength

/-! `CountRuleNear.Stmt`: the inputs of `CountRuleNear.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRuleNear.Stmt` without open inputs. -/
theorem CountRuleNear.proof : CountRuleNear.Stmt :=
  CountRuleNear.proof_of
    SigmaModel.CountRuleRawKeptNear.proof
    SigmaModel.CountTransferStrength.proof
    SigmaModel.CountTransferSmooth.proof
    SigmaModel.CountTransferCover.proof

end SigmaModel
