module

public import SigmaModel.Proofs.Bg.Oper.Wave.Group
public import SigmaModel.Proofs.FormCalc.Wave.Unique
public import SigmaModel.Statements.FormCalc.Assembly

/-!
# `FormCalc.WaveGroup.Stmt`

Existence and uniqueness for the first-order wave of L7402–L7407.
-/

public section

namespace SigmaModel.FormCalc

/-- Every closed, densely defined graph has exactly one first-order wave group. -/
theorem WaveGroup.proof : WaveGroup.Stmt :=
  waveGroup_of Bg.SpectrumWaveGroup.proof WaveUnique.proof

end SigmaModel.FormCalc
