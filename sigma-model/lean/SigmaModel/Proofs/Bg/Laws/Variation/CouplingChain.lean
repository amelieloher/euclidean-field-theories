module

public import SigmaModel.Statements.Bg.Laws.MaximalCoupling

/-!
# Coupling chains

`CouplingChain` proves the composition of the couplings used at L3826–L3843.


-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

theorem CouplingChain.proof : CouplingChain.Stmt := by
  intro X Y X' Y' _ _ _ _ μ ν π K K' κ h hκ
  constructor
  · rw [← h.1]
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.bind_apply (measurable_fst hs) κ.aemeasurable,
      Measure.bind_apply hs K.aemeasurable, lintegral_map (K.measurable_coe hs) measurable_fst]
    refine lintegral_congr fun p => ?_
    rw [← (hκ p).1, Measure.map_apply measurable_fst hs]
  · rw [← h.2]
    ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.bind_apply (measurable_snd hs) κ.aemeasurable,
      Measure.bind_apply hs K'.aemeasurable, lintegral_map (K'.measurable_coe hs) measurable_snd]
    refine lintegral_congr fun p => ?_
    rw [← (hκ p).2, Measure.map_apply measurable_snd hs]

end SigmaModel.Bg
