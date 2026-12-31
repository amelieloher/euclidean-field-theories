module

public import KPZ.Statements.Sec09b.Partition
import KPZ.Proofs.Closed.MeanAndHighValues
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sec09b.Partition

/-!
# `KPZ.partitionDisplacement`

The conditional proof `KPZ.partitionDisplacement_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.PartitionDisplacement.Stmt`, without hypotheses. -/
theorem KPZ.partitionDisplacement : KPZ.PartitionDisplacement.Stmt :=
  KPZ.partitionDisplacement_of
    KPZ.sizeGrows
    KPZ.meanAndHighValues

end
