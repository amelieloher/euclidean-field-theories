module

public import SigmaModel.Proofs.Loc.Bonds.Closed.LocBondMoment
public import SigmaModel.Proofs.Loc.CylinderPressure.Assembly
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure

/-! `LocRectangle.Stmt`: the inputs of `LocRectangle.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocRectangle.Stmt` without open inputs. -/
theorem LocRectangle.proof : LocRectangle.Stmt :=
  LocRectangle.proof_of
    SigmaModel.LocPressureExists.proof
    SigmaModel.LocRectanglePressure.proof
    SigmaModel.LocBondMoment.proof

end SigmaModel
