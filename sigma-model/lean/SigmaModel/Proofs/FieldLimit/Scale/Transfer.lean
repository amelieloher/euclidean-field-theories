module

public import SigmaModel.Statements.FieldLimit.Scale
import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
import SigmaModel.Proofs.Mass.Sides.Transfer

/-! FieldTransfer, L7906–L7911 and L8082: transfer of moments on a common patch. -/

public section

namespace SigmaModel

theorem FieldTransfer.proof_of (hwindow : CountWindow.Stmt) : FieldTransfer.Stmt :=
  fieldTransfer_of LocPressureExists.proof hwindow MassSides.proof

end SigmaModel
