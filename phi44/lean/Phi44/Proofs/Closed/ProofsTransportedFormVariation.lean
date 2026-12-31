module

public import Phi44.Statements.S7b.TransportedFormVariation
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsCoercivityWithMultiplier
import Phi44.Proofs.Closed.ProofsColumnContraction
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsTransferBounds
import Phi44.Proofs.Closed.ProofsTransportedFormFreshDifference
import Phi44.Proofs.Closed.ProofsTransportedFormRegular
import Phi44.Proofs.Closed.ProofsWeightRenewal
import Phi44.Proofs.S7.Deltaw
import Phi44.Proofs.S7b.Gibbs
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Mode
import Phi44.Proofs.S7b.Shift

/-!
# `Phi44.Proofs.transportedFormVariation`

The conditional proof `Phi44.Proofs.transportedFormVariation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransportedFormVariation.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transportedFormVariation : Phi44.TransportedFormVariation.Stmt :=
  Phi44.Proofs.transportedFormVariation_of
    Phi44.Proofs.transportedFormFreshDifference
    Phi44.Proofs.modeShift
    Phi44.Proofs.columnContraction
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.transferBounds
    Phi44.Proofs.coercivityWithMultiplier
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.boundsAtEveryFieldDeltaw
    Phi44.Proofs.weightRenewal
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.gibbsLawExpMoments
    Phi44.Proofs.hsInverseOfClassical
    Phi44.Proofs.transportedFormRegular

end
