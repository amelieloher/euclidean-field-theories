module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsInvariance
import Phi44Eps.Proofs.Closed.ProofsFixedPointRate
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessDerivatives
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.Closed.ProofsScalingLimitExists
import Phi44Eps.Proofs.S1112.Symmetry.Main

/-!
# `Phi44Eps.Proofs.scalingLimitSymmetry`

The conditional proof `Phi44Eps.Proofs.scalingLimitSymmetry_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ScalingLimitSymmetry.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.scalingLimitSymmetry : Phi44Eps.ScalingLimitSymmetry.Stmt :=
  Phi44Eps.Proofs.scalingLimitSymmetry_of
    Phi44Eps.Proofs.scalingLimitExists
    Phi44Eps.Proofs.fixedPointUniquenessFunctional
    Phi44Eps.Proofs.fixedPointUniquenessDerivatives
    Phi44Eps.Proofs.fixedPointLimitsInvariance
    Phi44Eps.Proofs.fixedPointCumulants
    Phi44Eps.Proofs.fixedPointRate

end
