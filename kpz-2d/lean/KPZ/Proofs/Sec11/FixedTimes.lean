module

public import KPZ.Statements.Sec11.LimitSteps
import KPZ.Proofs.Sec11.LimitIndependence
import KPZ.Proofs.Sec11.LimitInvariance

/-! The fixed-time part of Theorem 11.1, assembled from Steps 2 to 4 of its proof. -/

namespace KPZ

public theorem strong_limit_exists_and_fixed_time_properties_holds_of
    (h1 : Foundations.strong_limit_exists.Stmt)
    (h2 : Foundations.strong_limit_fixed_time_maximum.Stmt) :
    strong_limit_exists_and_fixed_time_properties.Stmt :=
  Foundations.strong_limit_exists_and_fixed_time_properties_of_steps h1 h2
    Foundations.strong_limit_independence_holds Foundations.strong_limit_invariance_holds

end KPZ
