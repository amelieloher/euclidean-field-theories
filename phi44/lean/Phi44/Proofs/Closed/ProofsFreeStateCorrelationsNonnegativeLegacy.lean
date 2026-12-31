module

public import Phi44.Statements.Foundations.P1.Gibbs
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.Foundations.Orphans.FreeStateCorrelationsNonnegative

/-!
# `Phi44.Proofs.freeStateCorrelationsNonnegativeLegacy`

The conditional proof `Phi44.Proofs.freeStateCorrelationsNonnegativeLegacy_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FreeStateCorrelationsNonnegative.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.freeStateCorrelationsNonnegativeLegacy : Phi44.FreeStateCorrelationsNonnegative.Stmt :=
  Phi44.Proofs.freeStateCorrelationsNonnegativeLegacy_of
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.griffithsGinibre

end
