module

public import SigmaModel.Proofs.Point.WaveLayer.Comparison
public import SigmaModel.Proofs.Point.WaveLayer.AmbientLayer
public import SigmaModel.Proofs.Point.WaveLocal.Assembly
public import SigmaModel.Proofs.Point.WaveMoved.Proof
public import SigmaModel.Proofs.Point.DifferenceGraph.Proof

/-! RangeWave, L7411–L7416, L7423–L7441.
Assemble the layer, exterior derivative and full-wave comparison. -/

public section

namespace SigmaModel

/-- Local wave comparison, conditional on the two ambient partial-gradient graph statements. -/
theorem RangeWave.proof_of (hPF : FormCalc.PartialFibre.Stmt)
    (hPC : FormCalc.PartialGraphClosed.Stmt) : RangeWave.Stmt := by
  have hc := RangeConditionalWave.proof_of hPF hPC
  have he := RangeWaveExterior.proof_of hc (RangeWaveMoved.proof_of hPC)
    RangeDifferenceGraph.proof (RangeWaveLayer.proof_of hPF hPC)
  exact WaveLayer.comparison_of hPC (RangeWaveLocal.proof_of hc) he

end SigmaModel
