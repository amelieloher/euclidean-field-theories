module

public import Phi44.Statements.S8b.MovingStop
import Phi44.Proofs.Closed.ProofsBareMassStep
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFittedEquation
import Phi44.Proofs.Closed.ProofsFlowGaussianAverages
import Phi44.Proofs.Closed.ProofsOneStep
import Phi44.Proofs.Closed.ProofsReferenceSymbols
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartEnergy
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsShooting
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.P1.Green
import Phi44.Proofs.S8b.Tangent

/-!
# `Phi44.Proofs.movingStop`

The conditional proof `Phi44.Proofs.movingStop_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.MovingStop.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.movingStop : Phi44.MovingStop.Stmt :=
  Phi44.Proofs.movingStop_of
    Phi44.Proofs.tunedMass
    Phi44.Proofs.shooting
    Phi44.Proofs.fittedEquation
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.referenceTotalsPartEnergy
    Phi44.Proofs.referenceSymbols
    Phi44.Proofs.oneStep
    Phi44.Proofs.bareMassStep
    Phi44.Proofs.flowGaussianAverages
    Phi44.Proofs.firstObservationPosteriorSite
    Phi44.Proofs.latticeGreenFunction
    Phi44.Proofs.energyExpansion

end
