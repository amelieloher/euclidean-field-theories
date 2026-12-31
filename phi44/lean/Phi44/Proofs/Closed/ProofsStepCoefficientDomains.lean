module

public import Phi44.Statements.Foundations.S8a.CoefficientDomains
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.S8a.CoefDom

/-!
# `Phi44.Proofs.stepCoefficientDomains`

The conditional proof `Phi44.Proofs.stepCoefficientDomains_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.StepCoefficientDomains.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.stepCoefficientDomains : Phi44.StepCoefficientDomains.Stmt :=
  Phi44.Proofs.stepCoefficientDomains_of
    Phi44.Proofs.referenceTotalsPartRef

end
