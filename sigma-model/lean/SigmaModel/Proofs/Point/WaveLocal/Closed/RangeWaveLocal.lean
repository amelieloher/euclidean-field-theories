module

public import SigmaModel.Proofs.Point.ConditionalWave.Closed.RangeConditionalWave
public import SigmaModel.Proofs.Point.WaveLocal.Local

/-! `RangeWaveLocal.Stmt`: the inputs of `RangeWaveLocal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeWaveLocal.Stmt` without open inputs. -/
theorem RangeWaveLocal.proof : RangeWaveLocal.Stmt :=
  RangeWaveLocal.proof_of
    SigmaModel.RangeConditionalWave.proof

end SigmaModel
