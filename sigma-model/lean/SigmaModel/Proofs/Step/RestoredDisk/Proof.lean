module

public import SigmaModel.Statements.Step.RestoredDiskAssembly
public import SigmaModel.Proofs.Exp.InputDensity.Integrable
public import SigmaModel.Proofs.Step.DiskReality.Reality

/-! # RestoredDisk (L1992–L2137, L6974–L7038)

The checked disk assembly combines pointwise restoration with the scalar,
smooth and signed-cover holomorphy estimates at common thresholds.
-/

public section

namespace SigmaModel

theorem RestoredDisk.proof_of (hR : Restore.Stmt) (hO : HolomorphicOutput.Stmt)
    (hJ : HolomorphicJetOutput.Stmt) (hS : RestoredDiskSums.Stmt)
    (hM : RestoredMaskChangeDiskSums.Stmt) (hC : RestoredCounterJets.Stmt)
    (hK : RestoredJoinMajorants.Stmt) (hH : RestoredDiskHolomorphic.Stmt) :
    RestoredDisk.Stmt :=
  restoredDisk (hR true) InputDensityIntegrable.proof hO hJ hS hM hC hK hH
    RestoredDiskReality.proof

end SigmaModel
