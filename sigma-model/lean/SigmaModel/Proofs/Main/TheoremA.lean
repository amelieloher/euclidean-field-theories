module

public import SigmaModel.Statements.Mass.Assembly

/-! t.mass: Theorem A from the named statements, through the checked assembly `theoremA_assembly`. -/

public section

namespace SigmaModel

/-- Theorem A (t.mass), with inputs that are proved elsewhere. -/
theorem TheoremA.proof_of
    (hplane : MassPlane.Stmt)
    (htrace : CountTrace.Stmt)
    (hsides : CountSides.Stmt)
    (hpressure : LocPressureExists.Stmt)
    (hrows : CountSpectra.Stmt)
    (hreal : CountRealTime.Stmt)
    (hrect : LocRectanglePressure.Stmt)
    (hdyadic : PlaneLimitAlongDyadic.Stmt) :
    TheoremA.Stmt :=
  theoremA_assembly hplane htrace hsides hpressure hrows hreal hrect hdyadic

end SigmaModel
