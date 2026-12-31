module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalFailureMany
public import SigmaModel.Proofs.Cal.OmissionMass.Proof
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Proof

/-! `CalRestrictedCoupling.Stmt`: the inputs of `CalRestrictedCoupling.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalRestrictedCoupling.Stmt` without open inputs. -/
theorem CalRestrictedCoupling.proof : CalRestrictedCoupling.Stmt :=
  CalRestrictedCoupling.proof_of
    SigmaModel.CalFailureMany.proof
    SigmaModel.CalOmissionMass.proof

end SigmaModel
