module

public import Phi44.Statements.S1314.Mobility
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCubicIntegral
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartBounds
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartLimits
import Phi44.Proofs.Closed.ProofsMobilityPartBound
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseStep
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsSourceResolvent
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S1314.MobilityExp

/-!
# `Phi44.Proofs.mobilityPartExpansion`

The conditional proof `Phi44.Proofs.mobilityPartExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.Mobility.partExpansion.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.mobilityPartExpansion : Phi44.Mobility.partExpansion.Stmt :=
  Phi44.Proofs.mobilityPartExpansion_of
    Phi44.Proofs.mobilityPartBound
    Phi44.Proofs.infiniteVolumePartLimits
    Phi44.Proofs.infiniteVolumePartBounds
    Phi44.Proofs.responseStep
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.cubicIntegral
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.tunedMass
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.sourceResolvent
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination

end
