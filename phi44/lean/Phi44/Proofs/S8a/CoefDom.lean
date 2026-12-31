module

public import Phi44.Statements.Foundations.S8a.CoefficientDomains

/-! The reference totals in Lemma 8.3 give positivity of the flow coefficient denominators. -/

namespace Phi44.Proofs

public theorem stepCoefficientDomains_of (h : ReferenceTotals.partRef.Stmt) :
    StepCoefficientDomains.Stmt :=
  StepCoefficientDomains.of_partRef h

end Phi44.Proofs
