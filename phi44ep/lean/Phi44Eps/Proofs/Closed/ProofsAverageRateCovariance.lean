module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMass
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsLipschitz
import Phi44Eps.Proofs.Closed.ProofsFixedPointRate
import Phi44Eps.Proofs.Closed.ProofsObservationCoupling
import Phi44Eps.Proofs.Closed.ProofsRescaledSecondMoment
import Phi44Eps.Proofs.Closed.ProofsScalingLimitExists
import Phi44Eps.Proofs.S1112.Rate.Covariance

/-!
# `Phi44Eps.Proofs.averageRateCovariance`

The conditional proof `Phi44Eps.Proofs.averageRateCovariance_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.AverageRate.partCovariance.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.averageRateCovariance : Phi44Eps.AverageRate.partCovariance.Stmt :=
  Phi44Eps.Proofs.averageRateCovariance_of
    Phi44Eps.Proofs.observationCoupling
    Phi44Eps.Proofs.fixedPointRate
    Phi44Eps.Proofs.rescaledSecondMoment
    Phi44Eps.Proofs.scalingLimitExists
    Phi44Eps.Proofs.fixedPointLimitsLipschitz
    Phi44Eps.Proofs.cutoffFixedPointDataMass

end
