module

public import KPZ.Statements.Sec06.TheoremAi
import KPZ.Proofs.Closed.WeakRadiusMeasurements
import KPZ.Proofs.Sec06.TheoremAi

/-!
# `KPZ.theoremAi`

The conditional proof `KPZ.theoremAi_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.TheoremAi.Stmt`, without hypotheses. -/
theorem KPZ.theoremAi : KPZ.TheoremAi.Stmt :=
  KPZ.theoremAi_of
    KPZ.weakRadiusMeasurements

end
