module

public import SigmaModel.Proofs.Loc.PressureNodes.Closed.LocPressureNodes
public import SigmaModel.Proofs.Loc.PressureShape.Pressure

/-! `LocSquareExcess.Stmt`: the inputs of `LocSquareExcess.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocSquareExcess.Stmt` without open inputs. -/
theorem LocSquareExcess.proof : LocSquareExcess.Stmt :=
  LocSquareExcess.proof_of
    SigmaModel.LocPressureNodes.proof

end SigmaModel
