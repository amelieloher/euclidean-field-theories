module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.Closed.ProofsExtremalMeasures
import Phi44.Proofs.Closed.ProofsGppsMagnetisation
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.GPPS

/-!
# `Phi44.Proofs.gppsCriterion`

The conditional proof `Phi44.Proofs.gppsCriterion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSCriterion.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsCriterion : Phi44.GPPSCriterion.Stmt :=
  Phi44.Proofs.gppsCriterion_of
    Phi44.Proofs.extremalMeasures
    Phi44.Proofs.dataGibbsIsProbability
    Phi44.Proofs.gppsMagnetisation

end
