module

public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.Screen.Entry.TraceMaximum

/-! `ScreenTraceMaximum.Stmt`: the inputs of `ScreenTraceMaximum.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenTraceMaximum.Stmt` without open inputs. -/
theorem ScreenTraceMaximum.proof : ScreenTraceMaximum.Stmt :=
  ScreenTraceMaximum.proof_of
    SigmaModel.FormCalc.TraceRatioBounds.proof

end SigmaModel
