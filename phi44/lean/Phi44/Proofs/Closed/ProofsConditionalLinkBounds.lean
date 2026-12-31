module

public import Phi44.Statements.S12.ConditionalLinkBounds
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsTransferBounds
import Phi44.Proofs.Closed.ProofsTransferMatrixSmoothInParameters
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.OneLink
import Phi44.Proofs.S7b.Gibbs

/-!
# `Phi44.Proofs.conditionalLinkBounds`

The conditional proof `Phi44.Proofs.conditionalLinkBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ConditionalLinkBounds.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.conditionalLinkBounds : Phi44.ConditionalLinkBounds.Stmt :=
  Phi44.Proofs.conditionalLinkBounds_of
    Phi44.Proofs.transferBounds
    Phi44.Proofs.hsInverseOfClassical
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.tunedMass
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.transferMatrixSmoothInParameters
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.flowDomain

end
