module

public import KPZ.Statements.Sec07.OrnsteinUhlenbeck
import KPZ.Proofs.Foundations.LinearField.FourierModes
import KPZ.Proofs.Sec07.Covariance

/-!
# `KPZ.directionalLinearCovariance_partField`

The conditional proof `KPZ.directionalLinearCovariance_partField_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.DirectionalLinearCovariance.partField.Stmt`, without hypotheses. -/
theorem KPZ.directionalLinearCovariance_partField : KPZ.DirectionalLinearCovariance.partField.Stmt :=
  KPZ.directionalLinearCovariance_partField_of
    KPZ.Foundations.stationaryHeatFourierModes

end
