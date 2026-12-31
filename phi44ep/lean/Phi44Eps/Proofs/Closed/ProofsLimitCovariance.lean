module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.Closed.ProofsCriticalLawDecay
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessShapes
import Phi44Eps.Proofs.Closed.ProofsRescaledSecondMoment
import Phi44Eps.Proofs.Closed.ProofsScalingLimitExists
import Phi44Eps.Proofs.S1112.Covariance.Main

/-!
# `Phi44Eps.Proofs.limitCovariance`

The conditional proof `Phi44Eps.Proofs.limitCovariance_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LimitCovariance.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.limitCovariance : Phi44Eps.LimitCovariance.Stmt :=
  Phi44Eps.Proofs.limitCovariance_of
    Phi44Eps.Proofs.scalingLimitExists
    Phi44Eps.Proofs.rescaledSecondMoment
    Phi44Eps.Proofs.fixedPointUniquenessShapes
    Phi44Eps.Proofs.fixedPointCumulants
    Phi44Eps.Proofs.criticalLawDecay

end
