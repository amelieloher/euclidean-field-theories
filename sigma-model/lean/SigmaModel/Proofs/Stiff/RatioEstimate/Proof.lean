module

public import SigmaModel.Statements.Stiff.Reference
import SigmaModel.Proofs.Stiff.RatioEstimate.Main
import SigmaModel.Proofs.Stiff.MapRegularity.Proof

/-!
# `ReferenceRatioEstimate`

P2:L2995--L3019. The finite-map regularity estimate, which
`ReferenceRatioEstimate.proof_of` takes as a hypothesis, is supplied here.
-/

public section

namespace SigmaModel

theorem ReferenceRatioEstimate.proof : ReferenceRatioEstimate.Stmt :=
  ReferenceRatioEstimate.proof_of CompactFiniteMapRegularity.proof

end SigmaModel
