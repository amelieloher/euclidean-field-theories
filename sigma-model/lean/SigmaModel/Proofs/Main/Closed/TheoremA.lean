module

public import SigmaModel.Proofs.Excess.RealTime.RealTime
public import SigmaModel.Proofs.Excess.Sides.Closed.CountSides
public import SigmaModel.Proofs.Excess.Spectra.Closed.CountTrace
public import SigmaModel.Proofs.Excess.Spectra.CountSpectra
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Proofs.Main.TheoremA
public import SigmaModel.Proofs.Mass.Witness.Closed.MassPlane
public import SigmaModel.Proofs.Reflection.Limits.Convergence

/-! `TheoremA.Stmt`: the inputs of `TheoremA.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremA.Stmt` without open inputs. -/
theorem TheoremA.proof : TheoremA.Stmt :=
  TheoremA.proof_of
    SigmaModel.MassPlane.proof
    SigmaModel.CountTrace.proof
    SigmaModel.CountSides.proof
    SigmaModel.LocPressureExists.proof
    SigmaModel.CountSpectra.proof
    SigmaModel.CountRealTime.proof
    SigmaModel.LocRectanglePressure.proof
    SigmaModel.PlaneLimitAlongDyadic.proof

end SigmaModel
