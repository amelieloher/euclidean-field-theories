module

public import Phi44.Statements.Foundations.S1011.FreeState
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.S1011.Free
import Phi44.Proofs.S9.DataProb

/-!
# `Phi44.Proofs.freeStateLaw`

The conditional proof `Phi44.Proofs.freeStateLaw_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FreeStateLaw.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.freeStateLaw : Phi44.FreeStateLaw.Stmt :=
  Phi44.Proofs.freeStateLaw_of
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.griffithsGinibre
    Phi44.Proofs.dataGibbsIsProbability

end
