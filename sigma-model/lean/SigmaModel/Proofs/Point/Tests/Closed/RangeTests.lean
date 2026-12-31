module

public import SigmaModel.Proofs.Excess.Window.Closed.CountWindow
public import SigmaModel.Proofs.Mass.Pairing.Closed.MassAngles
public import SigmaModel.Proofs.Point.Tests.RangeTests

/-! `RangeTests.Stmt`: the inputs of `RangeTests.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeTests.Stmt` without open inputs. -/
theorem RangeTests.proof : RangeTests.Stmt :=
  RangeTests.proof_of
    SigmaModel.MassAngles.proof
    SigmaModel.CountWindow.proof

end SigmaModel
