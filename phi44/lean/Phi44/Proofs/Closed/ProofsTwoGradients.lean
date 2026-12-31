module

public import Phi44.Statements.S1314.Ratio
import Phi44.Proofs.Closed.ProofsBochnerIdentity
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsConditionalChainRule
import Phi44.Proofs.Closed.ProofsCorrector
import Phi44.Proofs.Closed.ProofsCorrectorRandomField
import Phi44.Proofs.Closed.ProofsCorrectorResponseBridge
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsHResolventExistsUnique
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartLimits
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsLiftGradient
import Phi44.Proofs.Closed.ProofsLiftGradientWeak
import Phi44.Proofs.Closed.ProofsMobilityPartBound
import Phi44.Proofs.Closed.ProofsNoiseScore
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsSpinsToDomain
import Phi44.Proofs.Closed.ProofsTestedEquation
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransferOfGradients
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S12.SpinPot
import Phi44.Proofs.S1314.TwoGrad

/-!
# `Phi44.Proofs.twoGradients`

The conditional proof `Phi44.Proofs.twoGradients_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TwoGradients.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.twoGradients : Phi44.TwoGradients.Stmt :=
  Phi44.Proofs.twoGradients_of
    Phi44.Proofs.corrector
    Phi44.Proofs.correctorRandomField
    Phi44.Proofs.correctorResponseBridge
    Phi44.Proofs.noiseScore
    Phi44.Proofs.spinsToDomain
    Phi44.Proofs.testedEquation
    Phi44.Proofs.transferOfGradients
    Phi44.Proofs.conditionalChainRule
    Phi44.Proofs.liftGradient
    Phi44.Proofs.liftLaw
    Phi44.Proofs.bochnerIdentity
    Phi44.Proofs.oneFormIdentity
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.responseComparison
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.infiniteVolumePartLimits
    Phi44.Proofs.mobilityPartBound
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.formResolventExistsUnique
    Phi44.Proofs.hResolventExistsUnique
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.liftGradientWeak
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.spinPotentialRegular

end
