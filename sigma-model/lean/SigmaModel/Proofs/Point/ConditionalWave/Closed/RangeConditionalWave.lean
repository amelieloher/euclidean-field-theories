module

public import SigmaModel.Proofs.FormCalc.Partial.Fibre
public import SigmaModel.Proofs.FormCalc.PartialFibre.Proof
public import SigmaModel.Proofs.Point.ConditionalWave.ConditionalWave

/-! `RangeConditionalWave.Stmt`: the inputs of `RangeConditionalWave.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeConditionalWave.Stmt` without open inputs. -/
theorem RangeConditionalWave.proof : RangeConditionalWave.Stmt :=
  RangeConditionalWave.proof_of
    SigmaModel.FormCalc.PartialFibre.proof
    SigmaModel.FormCalc.PartialGraphClosed.proof

end SigmaModel
