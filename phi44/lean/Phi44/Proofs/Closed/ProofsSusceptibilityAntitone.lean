module

public import Phi44.Statements.Foundations.P1.Gibbs
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.P1.Gibbs
import Phi44.Proofs.S9.DataProb

/-!
# `Phi44.Proofs.susceptibilityAntitone`

The conditional proof `Phi44.Proofs.susceptibilityAntitone_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.SusceptibilityAntitone.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.susceptibilityAntitone : Phi44.SusceptibilityAntitone.Stmt :=
  Phi44.Proofs.susceptibilityAntitone_of
    Phi44.Proofs.griffithsGinibre
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.dataGibbsIsProbability
    Phi44.Proofs.freeStateLaw

end
