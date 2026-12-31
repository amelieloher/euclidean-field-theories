module

public import SigmaModel.Proofs.Point.WaveLocal.Local
public import SigmaModel.Statements.Point.WaveAssembly

/-! # RangeWaveDomain and RangeWaveExterior (L7423–L7438)
Apply the checked assemblies to locality and the remaining wave inputs. -/

public section

namespace SigmaModel

/-- Closed exterior domain and energy bound for the regional wave. -/
theorem RangeWaveDomain.proof_of (hc : RangeConditionalWave.Stmt)
    (hm : RangeWaveMoved.Stmt) (hg : RangeDifferenceGraph.Stmt) : RangeWaveDomain.Stmt :=
  rangeWaveDomain_of (RangeWaveLocal.proof_of hc) hm hg

/-- Exterior wave bound within the time window of the collar. -/
theorem RangeWaveExterior.proof_of (hc : RangeConditionalWave.Stmt)
    (hm : RangeWaveMoved.Stmt) (hg : RangeDifferenceGraph.Stmt)
    (hl : RangeWaveLayer.Stmt) : RangeWaveExterior.Stmt :=
  rangeWaveExterior_of (RangeWaveDomain.proof_of hc hm hg) hl

end SigmaModel
