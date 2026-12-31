module

public import SigmaModel.Proofs.Loc.PressureNodes.Closed.LocPressureNodes
public import SigmaModel.Proofs.Loc.PressureShape.Pressure

/-! `LocPressure.Stmt`: the inputs of `LocPressure.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocPressure.Stmt` without open inputs. -/
theorem LocPressure.proof : LocPressure.Stmt :=
  LocPressure.proof_of
    SigmaModel.LocPressureNodes.proof

end SigmaModel
