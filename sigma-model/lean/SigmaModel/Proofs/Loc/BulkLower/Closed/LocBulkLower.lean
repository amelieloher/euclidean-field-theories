module

public import SigmaModel.Proofs.Loc.BulkLower.Main
public import SigmaModel.Proofs.Loc.PinLower.Proof
public import SigmaModel.Proofs.Loc.PinUpper.Main

/-! `LocBulkLower.Stmt`: the inputs of `LocBulkLower.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocBulkLower.Stmt` without open inputs. -/
theorem LocBulkLower.proof : LocBulkLower.Stmt :=
  LocBulkLower.proof_of
    SigmaModel.LocPinLower.proof
    SigmaModel.LocPinUpper.proof

end SigmaModel
