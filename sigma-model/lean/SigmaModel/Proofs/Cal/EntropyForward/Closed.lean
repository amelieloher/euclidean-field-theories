module

public import SigmaModel.Statements.Cal.Entropy
import SigmaModel.Proofs.Cal.Assembled.CalRestrictedForward
import SigmaModel.Proofs.Cal.Assembled.Closed.CalFailureMany
import SigmaModel.Proofs.Cal.OmissionMass.Proof
import SigmaModel.Proofs.Cal.RestrictedCoupling.Proof
import SigmaModel.Proofs.Cal.RestrictedLipschitz.Proof
import SigmaModel.Proofs.Cal.EntropyForward.Proof

/-!
# `CalEntropyForward`, P2:L4728–4735 and L4780–4793

The inputs of `CalRestrictedForward` are proved, so `CalEntropyForward.proof_of` closes.
-/

public section

namespace SigmaModel

/-- `CalEntropyForward`: the forward half of `l.cal.entropy`. -/
theorem CalEntropyForward.proof : CalEntropyForward.Stmt :=
  CalEntropyForward.proof_of
    (CalRestrictedForward.proof_of
      (CalRestrictedCoupling.proof_of CalFailureMany.proof CalOmissionMass.proof)
      CalRestrictedLipschitz.proof)

end SigmaModel
