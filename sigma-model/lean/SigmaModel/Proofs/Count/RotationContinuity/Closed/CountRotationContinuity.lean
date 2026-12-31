module

public import SigmaModel.Proofs.Count.RawKept.Closed.CountRuleRawKeptNear
public import SigmaModel.Proofs.Count.RotationContinuity.Continuity
public import SigmaModel.Proofs.Count.RuleRestores.Closed.CountRuleHolomorphic
public import SigmaModel.Proofs.Count.RuleRestores.Closed.CountRuleRestores
public import SigmaModel.Proofs.Count.TransferCover.Closed.CountTransferCover
public import SigmaModel.Proofs.Count.TransferSmooth.Smooth
public import SigmaModel.Proofs.Count.TransferSmooth.Strength

/-! `CountRotationContinuity.Stmt`: the inputs of `CountRotationContinuity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRotationContinuity.Stmt` without open inputs. -/
theorem CountRotationContinuity.proof : CountRotationContinuity.Stmt :=
  CountRotationContinuity.proof_of
    SigmaModel.CountRuleRestores.proof
    SigmaModel.CountRuleHolomorphic.proof
    SigmaModel.CountRuleRawKeptNear.proof
    SigmaModel.CountTransferStrength.proof
    SigmaModel.CountTransferSmooth.proof
    SigmaModel.CountTransferCover.proof

end SigmaModel
