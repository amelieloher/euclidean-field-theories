module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsLawComparison
import Phi44Eps.Proofs.S10.Unique.Derivatives

/-!
# `Phi44Eps.Proofs.fixedPointUniquenessDerivatives`

The conditional proof `Phi44Eps.Proofs.fixedPointUniquenessDerivatives_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointUniqueness.partDerivatives.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointUniquenessDerivatives : Phi44Eps.FixedPointUniqueness.partDerivatives.Stmt :=
  Phi44Eps.Proofs.fixedPointUniquenessDerivatives_of
    Phi44Eps.Proofs.criticalLawDecay
    Phi44Eps.Proofs.lawComparison

end
