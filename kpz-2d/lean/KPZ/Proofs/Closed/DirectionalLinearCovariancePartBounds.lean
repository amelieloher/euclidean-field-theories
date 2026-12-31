module

public import KPZ.Statements.Sec07.OrnsteinUhlenbeck
import KPZ.Proofs.Sec07.Covariance

/-!
# `KPZ.directionalLinearCovariance_partBounds`

The conditional proof `KPZ.directionalLinearCovariance_partBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.DirectionalLinearCovariance.partBounds.Stmt`, without hypotheses. -/
theorem KPZ.directionalLinearCovariance_partBounds : KPZ.DirectionalLinearCovariance.partBounds.Stmt :=
  KPZ.directionalLinearCovariance_partBounds_of

end
