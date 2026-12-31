module

public import SigmaModel.Statements.Cal.Entropy
import SigmaModel.Proofs.Cal.EntropyJoint.Proof
import SigmaModel.Proofs.Cal.EntropyTransfer.Transfer
import SigmaModel.Proofs.Cal.Assembled.Closed.CalRestrictedForward
import SigmaModel.Proofs.Cal.Assembled.CalEntropyReverse
import SigmaModel.Proofs.Cal.Assembled.CalPinnedExterior
import SigmaModel.Proofs.Cal.SamplingLaw.Proof
import SigmaModel.Proofs.Cal.ReverseMGF.Main
import SigmaModel.Proofs.Cal.HistoryMGF.Main
import SigmaModel.Proofs.Cal.PinnedOneSite.Main
import SigmaModel.Proofs.Cal.PinnedOneSite.BoundarySum
import SigmaModel.Proofs.Cal.PinnedKernel.Proof
import SigmaModel.Proofs.Cal.MGFPinsker.Main
import SigmaModel.Proofs.Cal.PosteriorStep.Proof
import SigmaModel.Proofs.Cal.ResidualAgreement.Proof
import SigmaModel.Proofs.Cal.TiltProjection.Proof

/-!
# The joint window stability, assembled from its proved parts

Support for `TiltProjectedCoupling` (P2:L4744–4748, L4795–4815): every part of `CalEntropyJoint`
has a proof, which are assembled here.
-/

public section

namespace SigmaModel.TiltProjectedCoupling

/-- `CalEntropyJoint` without open inputs. -/
theorem entropyJoint : CalEntropyJoint.Stmt :=
  CalEntropyJoint.proof_of
    (CalEntropyTransfer.proof_of CalRestrictedForward.proof
      (CalEntropyReverse.proof_of CalSamplingLaw.proof
        (CalReverseMGF.proof_of CalHistoryMGF.proof CalPinnedOneSite.proof CalPinnedKernel.proof
          CalSamplingLaw.proof)
        CalMGFPinsker.proof)
      (CalPosteriorStep.proof_of CalPinnedKernel.proof
        (CalPinnedExterior.proof_of CalPinnedOneSite.proof CalPinnedBoundarySum.proof)
        CalResidualAgreement.proof))
    CalTiltProjection.proof

end SigmaModel.TiltProjectedCoupling
