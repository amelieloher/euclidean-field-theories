module

public import KPZ.Statements.Sec06.Covariance
import KPZ.Proofs.Sec06.FirstOrder

/-!
# `KPZ.smoothedCovarianceFirstOrder`

The conditional proof `KPZ.smoothedCovarianceFirstOrder_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.SmoothedCovarianceFirstOrder.Stmt`, without hypotheses. -/
theorem KPZ.smoothedCovarianceFirstOrder : KPZ.SmoothedCovarianceFirstOrder.Stmt :=
  KPZ.smoothedCovarianceFirstOrder_of

end
