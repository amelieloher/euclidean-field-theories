module

public import SigmaModel.Proofs.Point.ConditionalWave.Closed.RangeConditionalWave
public import SigmaModel.Proofs.Point.DifferenceGraph.Proof
public import SigmaModel.Proofs.Point.WaveLayer.Closed.RangeWaveLayer
public import SigmaModel.Proofs.Point.WaveLocal.Assembly
public import SigmaModel.Proofs.Point.WaveMoved.Closed.RangeWaveMoved

/-! `RangeWaveExterior.Stmt`: the inputs of `RangeWaveExterior.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeWaveExterior.Stmt` without open inputs. -/
theorem RangeWaveExterior.proof : RangeWaveExterior.Stmt :=
  RangeWaveExterior.proof_of
    SigmaModel.RangeConditionalWave.proof
    SigmaModel.RangeWaveMoved.proof
    SigmaModel.RangeDifferenceGraph.proof
    SigmaModel.RangeWaveLayer.proof

end SigmaModel
