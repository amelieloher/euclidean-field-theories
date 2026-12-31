module

public import Phi44.Statements.S1314.InfVol
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartBounds
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartLimits
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.S1314.Assemble

/-!
# `Phi44.Proofs.infiniteVolume`

The conditional proof `Phi44.Proofs.infiniteVolume_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.InfiniteVolume.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.infiniteVolume : Phi44.InfiniteVolume.Stmt :=
  Phi44.Proofs.infiniteVolume_of
    Phi44.Proofs.infiniteVolumePartLimits
    Phi44.Proofs.infiniteVolumePartBounds
    Phi44.Proofs.tunedFlowExists
    Phi44.Proofs.responseFamilyExistsUnique

end
