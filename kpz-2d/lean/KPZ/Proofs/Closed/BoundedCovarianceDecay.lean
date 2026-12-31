module

public import KPZ.Statements.Sec10.Decay
import KPZ.Proofs.Sec08.BoundedInput
import KPZ.Proofs.Sec08.Decay

/-!
# `KPZ.boundedCovarianceDecay`

The conditional proof `KPZ.boundedCovarianceDecay_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.BoundedCovarianceDecay.Stmt`, without hypotheses. -/
theorem KPZ.boundedCovarianceDecay : KPZ.BoundedCovarianceDecay.Stmt :=
  KPZ.boundedCovarianceDecay_of
    KPZ.boundedStationaryInput

end
