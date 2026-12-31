module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsLawComparison
import Phi44Eps.Proofs.S10.Unique.Main

/-!
# `Phi44Eps.Proofs.fixedPointUniqueness`

The conditional proof `Phi44Eps.Proofs.fixedPointUniqueness_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointUniqueness.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointUniqueness : Phi44Eps.FixedPointUniqueness.Stmt :=
  Phi44Eps.Proofs.fixedPointUniqueness_of
    Phi44Eps.Proofs.criticalLawDecay
    Phi44Eps.Proofs.lawComparison

end
