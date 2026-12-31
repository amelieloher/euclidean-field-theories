module

public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Measurable
public import SigmaModel.Statements.Spin.Inverse

/-! Joint measurability of the chart inverse, `SpinInverseMeasurable`, at L3351–L3356. -/

public section

open MeasureTheory

namespace SigmaModel

theorem SpinInverseMeasurable.proof : SpinInverseMeasurable.Stmt := by
  intro Ω I _ _ _ P m W f J hm hf hW
  have hterm := Bg.GaussianNeumannMeasurable.proof P m f
    (fun ω z i => Bg.coordDeriv i (W ω) z) hm hf hW
  refine measurable_pi_iff.mpr fun i => Finset.measurable_sum _ fun h _ => ?_
  exact (measurable_pi_apply i).comp (hterm h).2

end SigmaModel
