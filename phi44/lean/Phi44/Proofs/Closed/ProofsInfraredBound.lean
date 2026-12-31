module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.Infrared

/-!
# `Phi44.Proofs.infraredBound`

The conditional proof `Phi44.Proofs.infraredBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.InfraredBound.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.infraredBound : Phi44.InfraredBound.Stmt :=
  Phi44.Proofs.infraredBound_of
    Phi44.Proofs.dataGibbsIsProbability

end
