module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessDerivatives
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.S1112.Limit.Main

/-!
# `Phi44Eps.Proofs.scalingLimitExists`

The conditional proof `Phi44Eps.Proofs.scalingLimitExists_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ScalingLimitExists.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.scalingLimitExists : Phi44Eps.ScalingLimitExists.Stmt :=
  Phi44Eps.Proofs.scalingLimitExists_of
    Phi44Eps.Proofs.fixedPointUniquenessFunctional
    Phi44Eps.Proofs.fixedPointUniquenessDerivatives

end
