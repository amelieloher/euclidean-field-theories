module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Closed.MomentsPartInverse
import KPZ.Proofs.Closed.MomentsPartKernel
import KPZ.Proofs.Sec08.RemovalRatio

/-!
# `KPZ.removal_partRatio`

The conditional proof `KPZ.removal_partRatio_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Removal.partRatio.Stmt`, without hypotheses. -/
theorem KPZ.removal_partRatio : KPZ.Removal.partRatio.Stmt :=
  KPZ.removal_partRatio_of
    KPZ.moments_partKernel
    KPZ.moments_partInverse

end
