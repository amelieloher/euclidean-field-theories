module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Main
public import SigmaModel.Proofs.Stiff.Inverse.Proof

/-!
# TiltGrowthMeans, P2:L5503–5506 (proof at P2:L5465–5506)

`TiltGrowthMeans.proof_of` closed with `ConditionalInverse.proof`.
-/

public section

namespace SigmaModel

theorem TiltGrowthMeans.proof : TiltGrowthMeans.Stmt :=
  TiltGrowthMeans.proof_of ConditionalInverse.proof

end SigmaModel
