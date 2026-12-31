module

public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! The `LowWindowComparison` assembly at the common window and thresholds (L2012–L2060). -/

public section

namespace SigmaModel

theorem LowWindowComparison.proof_of (hR : LowWindowRetainedBound.Stmt)
    (hT : LowWindowTailBound.Stmt) (hB : FormalBounds.Stmt) : LowWindowComparison.Stmt :=
  lowWindowComparison hR hT hB

end SigmaModel
