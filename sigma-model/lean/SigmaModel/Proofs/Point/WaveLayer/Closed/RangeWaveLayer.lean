module

public import SigmaModel.Proofs.FormCalc.Partial.Fibre
public import SigmaModel.Proofs.FormCalc.PartialFibre.Proof
public import SigmaModel.Proofs.Point.WaveLayer.AmbientLayer

/-! `RangeWaveLayer.Stmt`: the inputs of `RangeWaveLayer.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeWaveLayer.Stmt` without open inputs. -/
theorem RangeWaveLayer.proof : RangeWaveLayer.Stmt :=
  RangeWaveLayer.proof_of
    SigmaModel.FormCalc.PartialFibre.proof
    SigmaModel.FormCalc.PartialGraphClosed.proof

end SigmaModel
