module

public import SigmaModel.Proofs.Cal.Assembled.CalRestrictedForward
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Closed.CalRestrictedCoupling
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Proof

/-! `CalRestrictedForward.Stmt`: the inputs of `CalRestrictedForward.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalRestrictedForward.Stmt` without open inputs. -/
theorem CalRestrictedForward.proof : CalRestrictedForward.Stmt :=
  CalRestrictedForward.proof_of
    SigmaModel.CalRestrictedCoupling.proof
    SigmaModel.CalRestrictedLipschitz.proof

end SigmaModel
