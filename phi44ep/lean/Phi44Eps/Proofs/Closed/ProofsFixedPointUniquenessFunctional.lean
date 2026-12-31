module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsLawComparison
import Phi44Eps.Proofs.S10.Unique.Functional

/-!
# `Phi44Eps.Proofs.fixedPointUniquenessFunctional`

The conditional proof `Phi44Eps.Proofs.fixedPointUniquenessFunctional_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointUniqueness.partFunctional.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointUniquenessFunctional : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt :=
  Phi44Eps.Proofs.fixedPointUniquenessFunctional_of
    Phi44Eps.Proofs.criticalLawDecay
    Phi44Eps.Proofs.lawComparison

end
