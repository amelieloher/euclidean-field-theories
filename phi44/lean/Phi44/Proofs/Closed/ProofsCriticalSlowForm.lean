module

public import Phi44.Statements.Foundations.P1b.Gradient
import Phi44.Proofs.Closed.ProofsCriticalGradientClosable
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.P1.Grad

/-!
# `Phi44.Proofs.criticalSlowForm`

The conditional proof `Phi44.Proofs.criticalSlowForm_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalSlowForm.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalSlowForm : Phi44.CriticalSlowForm.Stmt :=
  Phi44.Proofs.criticalSlowForm_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.criticalGradientClosable

end
