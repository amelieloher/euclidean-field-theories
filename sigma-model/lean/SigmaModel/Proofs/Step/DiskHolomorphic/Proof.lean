module

public import SigmaModel.Proofs.Step.DiskHolomorphic.CoverBranch
public import SigmaModel.Proofs.Step.DiskHolomorphic.SmoothBranch
public import SigmaModel.Proofs.Step.DiskHolomorphic.Inputs

/-! RestoredDiskHolomorphic (L7005–L7038), all three branches. -/

public section

namespace SigmaModel

theorem RestoredDiskHolomorphic.proof : RestoredDiskHolomorphic.Stmt := by
  intro part
  fin_cases part
  · exact DiskHolomorphic.disk_zero DiskHolomorphic.logInput
  · exact DiskHolomorphic.disk_one DiskHolomorphic.logInput DiskHolomorphic.nominalInput
  · exact DiskHolomorphic.disk_two DiskHolomorphic.logInput

end SigmaModel
