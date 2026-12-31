module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
import Phi44.Proofs.Closed.ProofsGppsCurrentExpansion
import Phi44.Proofs.Closed.ProofsGppsMixedCurrentLimit
import Phi44.Proofs.Closed.ProofsGppsPositivityOfTanglings
import Phi44.Proofs.Foundations.GPPS.Cluster

/-!
# `Phi44.Proofs.gppsUniqueInfiniteCluster`

The conditional proof `Phi44.Proofs.gppsUniqueInfiniteCluster_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSUniqueInfiniteCluster.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsUniqueInfiniteCluster : Phi44.GPPSUniqueInfiniteCluster.Stmt :=
  Phi44.Proofs.gppsUniqueInfiniteCluster_of
    Phi44.Proofs.gppsCurrentExpansion
    Phi44.Proofs.gppsPositivityOfTanglings
    Phi44.Proofs.gppsMixedCurrentLimit

end
