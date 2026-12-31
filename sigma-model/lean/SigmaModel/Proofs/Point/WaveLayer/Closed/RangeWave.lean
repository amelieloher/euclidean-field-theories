module

public import SigmaModel.Proofs.FormCalc.Partial.Fibre
public import SigmaModel.Proofs.FormCalc.PartialFibre.Proof
public import SigmaModel.Proofs.Point.WaveLayer.Wave

/-! `RangeWave.Stmt`: the inputs of `RangeWave.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeWave.Stmt` without open inputs. -/
theorem RangeWave.proof : RangeWave.Stmt :=
  RangeWave.proof_of
    SigmaModel.FormCalc.PartialFibre.proof
    SigmaModel.FormCalc.PartialGraphClosed.proof

end SigmaModel
