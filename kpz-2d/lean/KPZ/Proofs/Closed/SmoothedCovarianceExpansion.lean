module

public import KPZ.Statements.Sec06.Covariance
import KPZ.Proofs.Closed.BoundedCovarianceDecay
import KPZ.Proofs.Closed.SampledFunctionExpansion
import KPZ.Proofs.Sec06.Covariance
import KPZ.Proofs.Sec06.Expansion

/-!
# `KPZ.smoothedCovarianceExpansion`

The conditional proof `KPZ.smoothedCovarianceExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.SmoothedCovarianceExpansion.Stmt`, without hypotheses. -/
theorem KPZ.smoothedCovarianceExpansion : KPZ.SmoothedCovarianceExpansion.Stmt :=
  KPZ.smoothedCovarianceExpansion_of
    KPZ.boundedCovarianceDecay
    KPZ.sampledFunctionExpansion
    KPZ.observationExpansion

end
