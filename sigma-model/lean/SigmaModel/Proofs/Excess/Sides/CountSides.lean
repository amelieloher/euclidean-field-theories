module

public import SigmaModel.Statements.Excess.Assembly
public import SigmaModel.Proofs.Excess.Spectra.CountSpectra
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Proofs.Excess.Sides.Step
public import SigmaModel.Proofs.Excess.Sides.Limit

/-! `CountSides`, L7295–L7308, assembled from the rectangle and local limit estimates. -/

public section

namespace SigmaModel

theorem CountSides.proof_of (hrect : CountRect.Stmt) : CountSides.Stmt :=
  countSides_assembly CountSpectra.proof LocPressureExists.proof hrect
    CountSidesStep.proof CountSidesLimit.proof

end SigmaModel
