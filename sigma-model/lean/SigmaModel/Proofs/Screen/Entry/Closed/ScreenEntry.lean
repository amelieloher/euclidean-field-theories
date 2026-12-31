module

public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceFactorTwo
public import SigmaModel.Proofs.Loc.PressureShape.Closed.LocSquareExcess
public import SigmaModel.Proofs.Screen.Entry.Entry

/-! `ScreenEntry.Stmt`: the inputs of `ScreenEntry.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenEntry.Stmt` without open inputs. -/
theorem ScreenEntry.proof : ScreenEntry.Stmt :=
  ScreenEntry.proof_of
    SigmaModel.LocSquareExcess.proof
    SigmaModel.CostTraceFactorTwo.proof

end SigmaModel
