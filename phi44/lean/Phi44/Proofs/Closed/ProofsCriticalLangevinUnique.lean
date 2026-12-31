module

public import Phi44.Statements.Foundations.P1b.Dynamics
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFreeStateCorrelationsNonnegativeOfLimit
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.P1.DynUniq

/-!
# `Phi44.Proofs.criticalLangevinUnique`

The conditional proof `Phi44.Proofs.criticalLangevinUnique_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalLangevinUnique.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalLangevinUnique : Phi44.CriticalLangevinUnique.Stmt :=
  Phi44.Proofs.criticalLangevinUnique_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit

end
