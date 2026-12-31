module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.Pressure

/-!
# `Phi44.Proofs.pressureLimit`

The conditional proof `Phi44.Proofs.pressureLimit_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.PressureLimit.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.pressureLimit : Phi44.PressureLimit.Stmt :=
  Phi44.Proofs.pressureLimit_of
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.dataGibbsIsProbability

end
