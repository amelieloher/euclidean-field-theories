module

public import SigmaModel.Proofs.Tilt.SharedSplit.Proof
public import SigmaModel.Proofs.Tilt.RuleLipschitz.Proof

/-!
# `TiltSharedSplit` (P2:L5679–5693)

`TiltSharedSplit.proof_of` with its input `TiltRuleLipschitz`, which is proved in
`Proofs/Tilt/RuleLipschitz`.
-/

public section

namespace SigmaModel

theorem TiltSharedSplit.proof : TiltSharedSplit.Stmt :=
  TiltSharedSplit.proof_of TiltRuleLipschitz.proof

end SigmaModel
