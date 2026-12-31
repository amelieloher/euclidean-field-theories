module

public import KPZ.Statements.Sec06.ObservationExpansion
import KPZ.Proofs.Sec06.Expansion.LongInitial
import KPZ.Proofs.Sec06.ShortInitial

/-! Expansion of observations, Theorem 6.4. -/

namespace KPZ

public theorem observationExpansion : ObservationExpansion.Stmt :=
  observationExpansion_of_longInitial longInitialExpansion

end KPZ
