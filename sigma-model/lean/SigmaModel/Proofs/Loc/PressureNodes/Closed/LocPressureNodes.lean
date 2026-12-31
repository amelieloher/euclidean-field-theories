module

public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Loc.BulkLower.Closed.LocBulkLower
public import SigmaModel.Proofs.Loc.BulkUpper.Closed.LocBulkUpper
public import SigmaModel.Proofs.Loc.PinLower.Proof
public import SigmaModel.Proofs.Loc.PinUpper.Main
public import SigmaModel.Proofs.Loc.PressureNodes.Main

/-! `LocPressureNodes.Stmt`: the inputs of `LocPressureNodes.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocPressureNodes.Stmt` without open inputs. -/
theorem LocPressureNodes.proof : LocPressureNodes.Stmt :=
  LocPressureNodes.proof_of
    SigmaModel.RegularSetupExists.proof
    SigmaModel.LocPinLower.proof
    SigmaModel.LocPinUpper.proof
    SigmaModel.LocBulkLower.proof
    SigmaModel.LocBulkUpper.proof

end SigmaModel
