module

public import SigmaModel.Proofs.Loc.PressureNodes.Closed.LocPressureNodes
public import SigmaModel.Proofs.Loc.PressureShape.Pressure

/-! `LocPressureMesh.Stmt`: the inputs of `LocPressureMesh.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocPressureMesh.Stmt` without open inputs. -/
theorem LocPressureMesh.proof : LocPressureMesh.Stmt :=
  LocPressureMesh.proof_of
    SigmaModel.LocPressureNodes.proof

end SigmaModel
