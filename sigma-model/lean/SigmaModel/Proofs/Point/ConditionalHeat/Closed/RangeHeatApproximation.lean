module

public import SigmaModel.Proofs.FormCalc.Partial.Fibre
public import SigmaModel.Proofs.Point.ConditionalHeat.Approximation
public import SigmaModel.Proofs.Point.WaveLayer.Closed.RangeWave

/-! `RangeHeatApproximation.Stmt`: the inputs of `RangeHeatApproximation.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeHeatApproximation.Stmt` without open inputs. -/
theorem RangeHeatApproximation.proof : RangeHeatApproximation.Stmt :=
  RangeHeatApproximation.proof_of
    SigmaModel.FormCalc.PartialGraphClosed.proof
    SigmaModel.RangeWave.proof

end SigmaModel
