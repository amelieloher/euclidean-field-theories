module

public import SigmaModel.Proofs.Exp.Holomorphic.Closed.HolomorphicOutput
public import SigmaModel.Proofs.Exp.HolomorphicJets.Closed.HolomorphicJetOutput
public import SigmaModel.Proofs.Step.DiskHolomorphic.Proof
public import SigmaModel.Proofs.Step.DiskJoins.Closed.RestoredJoinMajorants
public import SigmaModel.Proofs.Step.DiskSums.CounterJets
public import SigmaModel.Proofs.Step.DiskSums.DiskSums
public import SigmaModel.Proofs.Step.Induction.Closed.Restore
public import SigmaModel.Proofs.Step.MaskChangeDisk.Closed.RestoredMaskChangeDiskSums
public import SigmaModel.Proofs.Step.RestoredDisk.Proof

/-! `RestoredDisk.Stmt`: the inputs of `RestoredDisk.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RestoredDisk.Stmt` without open inputs. -/
theorem RestoredDisk.proof : RestoredDisk.Stmt :=
  RestoredDisk.proof_of
    SigmaModel.Restore.proof
    SigmaModel.HolomorphicOutput.proof
    SigmaModel.HolomorphicJetOutput.proof
    SigmaModel.RestoredDiskSums.proof
    SigmaModel.RestoredMaskChangeDiskSums.proof
    SigmaModel.RestoredCounterJets.proof
    SigmaModel.RestoredJoinMajorants.proof
    SigmaModel.RestoredDiskHolomorphic.proof

end SigmaModel
