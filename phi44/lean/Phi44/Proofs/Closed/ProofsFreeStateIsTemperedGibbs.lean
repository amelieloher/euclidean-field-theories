module

public import Phi44.Statements.Foundations.P1.Gibbs
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.P1.Gibbs
import Phi44.Proofs.P1.Tempered
import Phi44.Proofs.S9.DataProb

/-!
# `Phi44.Proofs.freeStateIsTemperedGibbs`

The conditional proof `Phi44.Proofs.freeStateIsTemperedGibbs_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FreeStateIsTemperedGibbs.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.freeStateIsTemperedGibbs : Phi44.FreeStateIsTemperedGibbs.Stmt :=
  Phi44.Proofs.freeStateIsTemperedGibbs_of
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.specificationIsProbability
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.dataGibbsIsProbability

end
