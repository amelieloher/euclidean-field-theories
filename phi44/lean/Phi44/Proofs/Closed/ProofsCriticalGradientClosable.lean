module

public import Phi44.Statements.Foundations.P1b.Gradient
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.P1.Grad

/-!
# `Phi44.Proofs.criticalGradientClosable`

The conditional proof `Phi44.Proofs.criticalGradientClosable_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalGradientClosable.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalGradientClosable : Phi44.CriticalGradientClosable.Stmt :=
  Phi44.Proofs.criticalGradientClosable_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.freeStateLaw

end
