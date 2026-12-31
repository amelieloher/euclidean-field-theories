module

public import SigmaModel.Proofs.Exp.LargeStep.Scales
public import SigmaModel.Proofs.Count.RawTail.ScaleInput

/-! Use the proved common scales of L1016–L1030 in the nominal folding assembly. -/

public section

namespace SigmaModel.NominalFold

theorem largeStepInput : LargeStep.Stmt :=
  LargeStep.proof_of CountRawTail.scaleInput

end SigmaModel.NominalFold
