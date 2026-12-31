module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessDerivatives
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.S10.Rate.Main

/-!
# `Phi44Eps.Proofs.fixedPointRate`

The conditional proof `Phi44Eps.Proofs.fixedPointRate_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.FixedPointRate.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.fixedPointRate : Phi44Eps.FixedPointRate.Stmt :=
  Phi44Eps.Proofs.fixedPointRate_of
    Phi44Eps.Proofs.criticalLawDecay
    Phi44Eps.Proofs.fixedPointUniquenessFunctional
    Phi44Eps.Proofs.fixedPointUniquenessDerivatives

end
