/-
Copyright 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import KPZ.Defs.RandomMeasure.Random
public import KPZ.Proofs.Foundations.RandomMeasure.GeneralBorel

/-! # Measurability of random locally finite measures

On a locally compact second-countable Hausdorff space, a map into the positive Radon measures is
measurable for the vague Borel σ-algebra iff it is measurable for the σ-algebra of measure
evaluations.

Adapted from `Critical2DKPZ/RandomMeasure/Random.lean` (S. Armstrong, Critical2DKPZ, public Lean
library).
-/

public section

open MeasureTheory

namespace KPZ.RandomMeasure

/-- The evaluation and vague Borel sigma-algebras agree, so measurability into
the vague Borel space is equivalent to evaluation measurability. -/
theorem measurable_radonMap_iff_evaluation {Ω X : Type*}
    [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [BorelSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (F : Ω → PositiveRadonMeasure X) :
    @Measurable Ω (PositiveRadonMeasure X) inferInstance
        (@borel _ (vagueTopology X)) F ↔
      @Measurable Ω (PositiveRadonMeasure X) inferInstance
        (MeasurableSpace.comap Subtype.val inferInstance) F := by
  rw [eval_eq_vague_borel]

end KPZ.RandomMeasure

end
