module

public import Phi44.Statements.Foundations.P1.Gibbs
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.Foundations.Orphans.FreeStateExists

/-!
# `Phi44.Proofs.freeStateExistsLegacy`

The conditional proof `Phi44.Proofs.freeStateExistsLegacy_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FreeStateExists.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.freeStateExistsLegacy : Phi44.FreeStateExists.Stmt :=
  Phi44.Proofs.freeStateExistsLegacy_of
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.griffithsGinibre

end
