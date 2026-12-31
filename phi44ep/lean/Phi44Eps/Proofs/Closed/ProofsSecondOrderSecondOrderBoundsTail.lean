module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Phi44Eps.Proofs.Closed.ProofsCovarianceDefectFormula
import Phi44Eps.Proofs.Closed.ProofsCovarianceForcingBound
import Phi44Eps.Proofs.S1112.Second.Tail

/-!
# `Phi44Eps.Proofs.SecondOrder.secondOrderBoundsTail`

The conditional proof `Phi44Eps.Proofs.SecondOrder.secondOrderBoundsTail_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.SecondOrderBounds.partTail.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.SecondOrder.secondOrderBoundsTail : Phi44Eps.SecondOrderBounds.partTail.Stmt :=
  Phi44Eps.Proofs.SecondOrder.secondOrderBoundsTail_of
    Phi44Eps.Proofs.covarianceForcingBound
    Phi44Eps.Proofs.covarianceDefectFormula

end
