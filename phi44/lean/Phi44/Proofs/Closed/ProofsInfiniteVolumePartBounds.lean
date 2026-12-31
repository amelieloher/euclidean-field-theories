module

public import Phi44.Statements.S1314.InfVol
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartLimits
import Phi44.Proofs.Closed.ProofsResponseAllMomenta
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsShortWaves
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S1314.InfBounds
import Phi44.Proofs.S1314.TorusExist

/-!
# `Phi44.Proofs.infiniteVolumePartBounds`

The conditional proof `Phi44.Proofs.infiniteVolumePartBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.InfiniteVolume.partBounds.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.infiniteVolumePartBounds : Phi44.InfiniteVolume.partBounds.Stmt :=
  Phi44.Proofs.infiniteVolumePartBounds_of
    Phi44.Proofs.infiniteVolumePartLimits
    Phi44.Proofs.responseComparison
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.shortWaves
    Phi44.Proofs.responseAllMomenta
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.tunedMass
    Phi44.Proofs.torusLangevinExists
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination

end
