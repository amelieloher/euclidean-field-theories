module

public import SigmaModel.Proofs.Tilt.RuleLipschitz.Proof
public import SigmaModel.Proofs.Tilt.SharedCompare.Proof

/-! `TiltSharedCompare.Stmt`: the inputs of `TiltSharedCompare.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltSharedCompare.Stmt` without open inputs. -/
theorem TiltSharedCompare.proof : TiltSharedCompare.Stmt :=
  TiltSharedCompare.proof_of
    SigmaModel.TiltRuleLipschitz.proof

end SigmaModel
