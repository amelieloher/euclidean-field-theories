module

public import Phi44.Statements.Foundations.Fnd.GPPS.Magnetisation
import Phi44.Proofs.Closed.ProofsExtremalMeasures
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGppsCurrentExpansion
import Phi44.Proofs.Closed.ProofsGppsMixedCurrentLimit
import Phi44.Proofs.Closed.ProofsGppsPositivityOfTanglings
import Phi44.Proofs.Closed.ProofsGppsTangledSwitching
import Phi44.Proofs.Closed.ProofsGppsUniqueInfiniteCluster
import Phi44.Proofs.Foundations.GPPS.Perc

/-!
# `Phi44.Proofs.gppsPercolationBoundsFreeCorrelation`

The conditional proof `Phi44.Proofs.gppsPercolationBoundsFreeCorrelation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSPercolationBoundsFreeCorrelation.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsPercolationBoundsFreeCorrelation : Phi44.GPPSPercolationBoundsFreeCorrelation.Stmt :=
  Phi44.Proofs.gppsPercolationBoundsFreeCorrelation_of
    Phi44.Proofs.gppsCurrentExpansion
    Phi44.Proofs.gppsTangledSwitching
    Phi44.Proofs.gppsPositivityOfTanglings
    Phi44.Proofs.gppsMixedCurrentLimit
    Phi44.Proofs.gppsUniqueInfiniteCluster
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.extremalMeasures

end
