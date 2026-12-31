module

public import SigmaModel.Proofs.FormCalc.Partial.Fibre
public import SigmaModel.Proofs.FormCalc.PartialFibre.Proof
public import SigmaModel.Proofs.Point.ConditionalHeat.Conditional

/-! `RangeConditionalHeat.Stmt`: the inputs of `RangeConditionalHeat.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeConditionalHeat.Stmt` without open inputs. -/
theorem RangeConditionalHeat.proof : RangeConditionalHeat.Stmt :=
  RangeConditionalHeat.proof_of
    SigmaModel.FormCalc.PartialFibre.proof
    SigmaModel.FormCalc.PartialGraphClosed.proof

end SigmaModel
