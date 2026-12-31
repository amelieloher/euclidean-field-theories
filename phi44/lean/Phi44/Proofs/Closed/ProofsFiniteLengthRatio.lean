module

public import Phi44.Statements.S1314.Ratio
import Phi44.Proofs.Closed.ProofsAnalyticity
import Phi44.Proofs.Closed.ProofsAveragedGradients
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsCriticalCovariance
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsCriticalSymbolExpansion
import Phi44.Proofs.Closed.ProofsCubicIntegral
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsFlowStiffnessEq
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartBounds
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartLimits
import Phi44.Proofs.Closed.ProofsMobilityEqLimit
import Phi44.Proofs.Closed.ProofsMobilityPartBound
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsSmallMomenta
import Phi44.Proofs.Closed.ProofsSourceResolvent
import Phi44.Proofs.Closed.ProofsTestedEquation
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransferOfGradients
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTwoGradients
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S12.SpinPot
import Phi44.Proofs.S1314.Ratio

/-!
# `Phi44.Proofs.finiteLengthRatio`

The conditional proof `Phi44.Proofs.finiteLengthRatio_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FiniteLengthRatio.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.finiteLengthRatio : Phi44.FiniteLengthRatio.Stmt :=
  Phi44.Proofs.finiteLengthRatio_of
    Phi44.Proofs.analyticity
    Phi44.Proofs.infiniteVolumePartLimits
    Phi44.Proofs.infiniteVolumePartBounds
    Phi44.Proofs.smallMomenta
    Phi44.Proofs.criticalCovariance
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowStiffnessEq
    Phi44.Proofs.criticalSymbolExpansion
    Phi44.Proofs.twoGradients
    Phi44.Proofs.cubicIntegral
    Phi44.Proofs.mobilityPartBound
    Phi44.Proofs.testedEquation
    Phi44.Proofs.averagedGradients
    Phi44.Proofs.sourceResolvent
    Phi44.Proofs.flowExports
    Phi44.Proofs.transferOfGradients
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.formResolventExistsUnique
    Phi44.Proofs.mobilityEqLimit
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination

end
