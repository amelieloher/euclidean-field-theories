module

public import Phi44.Statements.S9.ExtremalMeasures
import Phi44.Proofs.Closed.ProofsFkgContinuous
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.Closed.ProofsPressureLimit
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.Extremal

/-!
# `Phi44.Proofs.extremalMeasures`

The conditional proof `Phi44.Proofs.extremalMeasures_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ExtremalMeasures.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.extremalMeasures : Phi44.ExtremalMeasures.Stmt :=
  Phi44.Proofs.extremalMeasures_of
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.pressureLimit
    Phi44.Proofs.fkgContinuous
    Phi44.Proofs.griffithsGinibre
    Phi44.Proofs.dataGibbsIsProbability

end
