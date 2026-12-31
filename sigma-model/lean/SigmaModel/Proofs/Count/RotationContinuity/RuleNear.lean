module

public import SigmaModel.Proofs.Count.RawTail.Proof
public import SigmaModel.Proofs.Count.Distance.Distance

/-! # CountRuleNear (L7055–L7092)

The local strength, smooth and cover transfers give continuity after restoration
from the raw tail and retained-pattern estimates.
-/

public section

namespace SigmaModel

theorem CountRuleNear.proof_of (hk : CountRuleRawKeptNear.Stmt)
    (hs : CountTransferStrength.Stmt) (hf : CountTransferSmooth.Stmt)
    (hc : CountTransferCover.Stmt) : CountRuleNear.Stmt :=
  countRuleNear_of_parts CountRuleRawTail.proof hk CountRawTriangle.proof hs hf hc

end SigmaModel
