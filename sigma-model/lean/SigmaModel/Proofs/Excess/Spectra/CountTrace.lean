module

public import SigmaModel.Statements.Excess.Assembly
public import SigmaModel.Proofs.Excess.RealTime.RealTime
public import SigmaModel.Proofs.Excess.Doubling.Count
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure

/-! `CountTrace`, L7220–L7278.
The initial-width and doubling statements combine by `countTrace_assembly`. -/

public section

namespace SigmaModel

theorem CountTrace.proof_of (hinit : CountInitialWidth.Stmt) : CountTrace.Stmt :=
  countTrace_assembly CountRealTime.proof LocRectanglePressure.proof hinit CountDoubling.proof

end SigmaModel
