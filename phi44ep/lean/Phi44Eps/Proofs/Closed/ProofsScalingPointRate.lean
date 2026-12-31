module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.Closed.ProofsAverageRateCovariance
import Phi44Eps.Proofs.Closed.ProofsLimitCovariance
import Phi44Eps.Proofs.S1112.Point.Main

/-!
# `Phi44Eps.Proofs.scalingPointRate`

The conditional proof `Phi44Eps.Proofs.scalingPointRate_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ScalingPointRate.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.scalingPointRate : Phi44Eps.ScalingPointRate.Stmt :=
  Phi44Eps.Proofs.scalingPointRate_of
    Phi44Eps.Proofs.averageRateCovariance
    Phi44Eps.Proofs.limitCovariance

end
