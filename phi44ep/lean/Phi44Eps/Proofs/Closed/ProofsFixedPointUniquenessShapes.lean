module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsLawComparison
import Phi44Eps.Proofs.S10.Unique.Shapes

/-!
# `Phi44Eps.Proofs.fixedPointUniquenessShapes`

The conditional proof `Phi44Eps.Proofs.fixedPointUniquenessShapes_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointUniqueness.partShapes.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointUniquenessShapes : Phi44Eps.FixedPointUniqueness.partShapes.Stmt :=
  Phi44Eps.Proofs.fixedPointUniquenessShapes_of
    Phi44Eps.Proofs.criticalLawDecay
    Phi44Eps.Proofs.lawComparison

end
