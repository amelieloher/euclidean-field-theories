module

public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Local
public import YMFlow.Lib.Misc.Misc10

/-!
# YMFlow.Lib.Taylor.RL1

Library subject `Taylor`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.LocalFn.Tower`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem jointLaw_fst (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    (F.jointLaw m hm1).map Prod.fst = F.law m hm1.prev := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law F m hm1.prev
  haveI : IsProbabilityMeasure ((noiseField N (F.side (m + 1)) (F.βs m)).prod
    (omegaLaw (F.side (m + 1)))) := inferInstance
  rw [Flow.jointLaw, Measure.map_map measurable_fst (F.measurable_pairMap m hm1)]
  have : (Prod.fst ∘ F.pairMap m hm1) = Prod.fst := rfl
  rw [this, Measure.map_fst_prod]
  simp

end YMFlow.Lib.Taylor
