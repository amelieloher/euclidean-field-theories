module

public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Closed.KernelCloseFactors
import KPZ.Proofs.Sec05.Designated

/-!
# `KPZ.designatedPairs_holds`

The conditional proof `KPZ.designatedPairs_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.DesignatedPairs.Stmt`, without hypotheses. -/
theorem KPZ.designatedPairs_holds : KPZ.DesignatedPairs.Stmt :=
  KPZ.designatedPairs_holds_of
    KPZ.kernelCloseFactors

end
