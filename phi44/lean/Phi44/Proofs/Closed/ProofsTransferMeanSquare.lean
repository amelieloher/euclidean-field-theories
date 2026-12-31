module

public import Phi44.Statements.S12.TransferMeanSquare
import Phi44.Proofs.Closed.ProofsAdmissibilityPreserved
import Phi44.Proofs.Closed.ProofsBochnerIdentity
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsConditionalExpectationGradient
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Closed.ProofsConditionalLinkBounds
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsTransferMatrixOneSitePotential
import Phi44.Proofs.Closed.ProofsTransferMatrixSmoothInParameters
import Phi44.Proofs.Closed.ProofsTransportedFormExists
import Phi44.Proofs.Closed.ProofsTransportedFormRegular
import Phi44.Proofs.Closed.ProofsTransportedFormVariation
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Phi44.Proofs.S12.Metric
import Phi44.Proofs.S12.SpinPot

/-!
# `Phi44.Proofs.transferMeanSquare`

The conditional proof `Phi44.Proofs.transferMeanSquare_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransferMeanSquare.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transferMeanSquare : Phi44.TransferMeanSquare.Stmt :=
  Phi44.Proofs.transferMeanSquare_of
    Phi44.Proofs.conditionalLinkBounds
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.flowExports
    Phi44.Proofs.bochnerIdentity
    Phi44.Proofs.transportedFormVariation
    Phi44.Proofs.admissibilityPreserved
    Phi44.Proofs.tunedMass
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.schurTest
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.transferMatrixOneSitePotential
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.transportedFormExists
    Phi44.Proofs.transportedFormRegular
    Phi44.Proofs.conditionalExpectationGradient
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.chainDomination
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.flowDomain
    Phi44.Proofs.transferMatrixSmoothInParameters

end
