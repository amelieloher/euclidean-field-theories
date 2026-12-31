module

public import SigmaModel.Proofs.Count.RawTail.Proof
public import SigmaModel.Proofs.Count.RuleDisk.Proof
public import SigmaModel.Proofs.Count.Contract.Contract

/-! # CountRotationContinuity (L7055–L7099)

The common restoration rule satisfies fixed-depth continuity by the raw comparison,
local transfers, disk estimate and contraction.
-/

public section

namespace SigmaModel

theorem CountRotationContinuity.proof_of (hr : CountRuleRestores.Stmt)
    (hh : CountRuleHolomorphic.Stmt) (hk : CountRuleRawKeptNear.Stmt)
    (hs : CountTransferStrength.Stmt) (hf : CountTransferSmooth.Stmt)
    (hw : CountTransferCover.Stmt) : CountRotationContinuity.Stmt :=
  assembleCountRotationContinuity hr hh CountRuleDisk.proof CountAdmittedNorm.proof
    CountDistanceLaws.proof CountContract.proof CountRuleRawTail.proof hk
    CountRawTriangle.proof hs hf hw

end SigmaModel
