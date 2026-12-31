module

public import Phi44.Statements.S1314.Mobility
import Phi44.Proofs.Closed.ProofsAveragedGradients
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsConditionalChainRule
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsGaussianChainComparison
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsOddObservable
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsSourceResolvent
import Phi44.Proofs.Closed.ProofsTestedEquation
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransferOfGradients
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsWickMoments
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S12.SpinPot
import Phi44.Proofs.S1314.Cubic

/-!
# `Phi44.Proofs.cubicIntegral`

The conditional proof `Phi44.Proofs.cubicIntegral_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CubicIntegral.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.cubicIntegral : Phi44.CubicIntegral.Stmt :=
  Phi44.Proofs.cubicIntegral_of
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.sourceResolvent
    Phi44.Proofs.formResolventExistsUnique
    Phi44.Proofs.gaussianChainComparison
    Phi44.Proofs.wickMoments
    Phi44.Proofs.oddObservable
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.responseComparison
    Phi44.Proofs.testedEquation
    Phi44.Proofs.averagedGradients
    Phi44.Proofs.conditionalChainRule
    Phi44.Proofs.transferOfGradients
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.chainConsistency

end
