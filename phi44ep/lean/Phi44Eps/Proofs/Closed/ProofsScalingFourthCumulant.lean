module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointData
import Phi44Eps.Proofs.Closed.ProofsFixedShapeLeading
import Phi44Eps.Proofs.Closed.ProofsLimitCovariance
import Phi44Eps.Proofs.Closed.ProofsRescaledSecondMoment
import Phi44Eps.Proofs.Closed.ProofsScalingLimitExists
import Phi44Eps.Proofs.S1112.Fourth.Main

/-!
# `Phi44Eps.Proofs.scalingFourthCumulant`

The conditional proof `Phi44Eps.Proofs.scalingFourthCumulant_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ScalingFourthCumulant.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.scalingFourthCumulant : Phi44Eps.ScalingFourthCumulant.Stmt :=
  Phi44Eps.Proofs.scalingFourthCumulant_of
    Phi44Eps.Proofs.scalingLimitExists
    Phi44Eps.Proofs.rescaledSecondMoment
    Phi44Eps.Proofs.fixedPointCumulants
    Phi44Eps.Proofs.fixedShapeLeading
    Phi44Eps.Proofs.fixedPointData
    Phi44Eps.Proofs.limitCovariance

end
