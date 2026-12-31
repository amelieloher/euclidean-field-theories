module

public import SigmaModel.Proofs.Stiff.GluedCovariance.Proof
public import SigmaModel.Proofs.Stiff.DiskExtension.Main

/-!
# `GluedCovariance` (P2:L2784–2798, e.clk.disk)

The covariance estimate for every mixture of the four potentials, with distances in the common
graph. This file supplies `CentreDiskExtension` to `GluedCovariance.proof_of`.
-/

public section

namespace SigmaModel

/-- P2:L2784–2798, e.clk.disk. -/
theorem GluedCovariance.proof : GluedCovariance.Stmt :=
  GluedCovariance.proof_of CentreDiskExtension.proof

end SigmaModel
