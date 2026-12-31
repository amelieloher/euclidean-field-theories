module

public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.Moment

/-!
# `Phi44.Proofs.gibbsMoments`

The conditional proof `Phi44.Proofs.gibbsMoments_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GibbsMoments.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gibbsMoments : Phi44.GibbsMoments.Stmt :=
  Phi44.Proofs.gibbsMoments_of
    Phi44.Proofs.dataGibbsIsProbability

end
