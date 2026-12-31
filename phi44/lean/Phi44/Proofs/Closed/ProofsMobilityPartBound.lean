module

public import Phi44.Statements.S1314.Mobility
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartBounds
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartLimits
import Phi44.Proofs.Closed.ProofsSmallMomenta
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S1314.Mobility

/-!
# `Phi44.Proofs.mobilityPartBound`

The conditional proof `Phi44.Proofs.mobilityPartBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.Mobility.partBound.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.mobilityPartBound : Phi44.Mobility.partBound.Stmt :=
  Phi44.Proofs.mobilityPartBound_of
    Phi44.Proofs.infiniteVolumePartLimits
    Phi44.Proofs.infiniteVolumePartBounds
    Phi44.Proofs.smallMomenta
    Phi44.Proofs.tunedMass

end
