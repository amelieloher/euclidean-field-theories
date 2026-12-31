module

public import KPZ.Statements.Sec06.Functions
import KPZ.Proofs.Sec06.Expansion
import KPZ.Proofs.Sec06.Functions

/-!
# `KPZ.sampledFunctionExpansion`

The conditional proof `KPZ.sampledFunctionExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.SampledFunctionExpansion.Stmt`, without hypotheses. -/
theorem KPZ.sampledFunctionExpansion : KPZ.SampledFunctionExpansion.Stmt :=
  KPZ.sampledFunctionExpansion_of
    KPZ.observationExpansion

end
