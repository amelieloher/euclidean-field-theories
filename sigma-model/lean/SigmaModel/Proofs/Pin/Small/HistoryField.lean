module

public import SigmaModel.Statements.Pin.Assembly

/-! PinHistoryField, L4306–L4311 and L4362. The diagonal history product is the
identity and the strictly later product vanishes. -/

public section

namespace SigmaModel

theorem PinHistoryField.proof : PinHistoryField.Stmt :=
  pinHistoryField_of_def

end SigmaModel
