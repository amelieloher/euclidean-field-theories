module

public import SigmaModel.Proofs.Loc.BulkUpper.Upper
public import SigmaModel.Proofs.Loc.PinUpper.Main

/-! `LocBulkUpper.Stmt`: the inputs of `LocBulkUpper.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocBulkUpper.Stmt` without open inputs. -/
theorem LocBulkUpper.proof : LocBulkUpper.Stmt :=
  LocBulkUpper.proof_of
    SigmaModel.LocPinUpper.proof

end SigmaModel
