module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessDerivatives
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.S1112.Limit.SecondMoment

/-!
# `Phi44Eps.Proofs.rescaledSecondMoment`

The conditional proof `Phi44Eps.Proofs.rescaledSecondMoment_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.RescaledSecondMoment.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.rescaledSecondMoment : Phi44Eps.RescaledSecondMoment.Stmt :=
  Phi44Eps.Proofs.rescaledSecondMoment_of
    Phi44Eps.Proofs.fixedPointUniquenessFunctional
    Phi44Eps.Proofs.fixedPointUniquenessDerivatives

end
