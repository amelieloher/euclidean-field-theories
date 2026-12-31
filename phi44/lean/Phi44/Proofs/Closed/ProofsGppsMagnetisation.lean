module

public import Phi44.Statements.Foundations.Fnd.GPPS.Magnetisation
import Phi44.Proofs.Closed.ProofsExtremalMeasures
import Phi44.Proofs.Closed.ProofsGppsCurrentExpansion
import Phi44.Proofs.Closed.ProofsGppsMixedCurrentLimit
import Phi44.Proofs.Closed.ProofsGppsPercolationBoundsFreeCorrelation
import Phi44.Proofs.Closed.ProofsGppsPositivityOfTanglings
import Phi44.Proofs.Closed.ProofsGppsTangledSwitching
import Phi44.Proofs.Foundations.GPPS.Mag

/-!
# `Phi44.Proofs.gppsMagnetisation`

The conditional proof `Phi44.Proofs.gppsMagnetisation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSMagnetisation.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsMagnetisation : Phi44.GPPSMagnetisation.Stmt :=
  Phi44.Proofs.gppsMagnetisation_of
    Phi44.Proofs.gppsCurrentExpansion
    Phi44.Proofs.gppsTangledSwitching
    Phi44.Proofs.gppsPositivityOfTanglings
    Phi44.Proofs.gppsMixedCurrentLimit
    Phi44.Proofs.gppsPercolationBoundsFreeCorrelation
    Phi44.Proofs.extremalMeasures

end
