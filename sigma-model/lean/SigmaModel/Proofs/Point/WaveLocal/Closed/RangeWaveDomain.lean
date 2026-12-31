module

public import SigmaModel.Proofs.Point.ConditionalWave.Closed.RangeConditionalWave
public import SigmaModel.Proofs.Point.DifferenceGraph.Proof
public import SigmaModel.Proofs.Point.WaveLocal.Assembly
public import SigmaModel.Proofs.Point.WaveMoved.Closed.RangeWaveMoved

/-! `RangeWaveDomain.Stmt`: the inputs of `RangeWaveDomain.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeWaveDomain.Stmt` without open inputs. -/
theorem RangeWaveDomain.proof : RangeWaveDomain.Stmt :=
  RangeWaveDomain.proof_of
    SigmaModel.RangeConditionalWave.proof
    SigmaModel.RangeWaveMoved.proof
    SigmaModel.RangeDifferenceGraph.proof

end SigmaModel
