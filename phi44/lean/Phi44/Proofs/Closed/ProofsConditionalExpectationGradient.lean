module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.Closed.ProofsGibbsLawTiltGradient
import Phi44.Proofs.S7b.Grad

/-!
# `Phi44.Proofs.conditionalExpectationGradient`

The conditional proof `Phi44.Proofs.conditionalExpectationGradient_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ConditionalExpectation.Gradient.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.conditionalExpectationGradient : Phi44.ConditionalExpectation.Gradient.Stmt :=
  Phi44.Proofs.conditionalExpectationGradient_of
    Phi44.Proofs.gibbsLawTiltGradient

end
