module

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Height

/-!
# Measurable periodic heights

In (2.5), the height is a random element of the space with the supremum norm. Its values on a
fixed dense sequence determine its law.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

/-- The supremum norm space used in (2.5) is second countable for a finite positive period. -/
public theorem secondCountable_height {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    SecondCountableTopology (PeriodicHeight l) :=
  (Foundations.SemigroupDerivative.closedEmbedding_height hl hlt).isEmbedding
    |>.secondCountableTopology

/-- The countable evaluations used to identify laws of the periodic heights in (2.5). -/
@[expose] public noncomputable def evalHeightSeq {l : ℝ≥0∞}
    (g : PeriodicHeight l) (i : ℕ) : ℝ := g.1 (denseSeq Plane i)

/-- Evaluation on a fixed dense set identifies the Borel law of a periodic height. -/
public theorem measurableEmbedding_evalHeightSeq {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    MeasurableEmbedding (evalHeightSeq (l := l)) := by
  have := secondCountable_height hl hlt
  have : PolishSpace (PeriodicHeight l) := inferInstance
  exact (Measurable.of_eval fun i =>
    (PeriodicHeight.evalCLM (denseSeq Plane i)).continuous.measurable)
    |>.measurableEmbedding (fun f g hfg => PeriodicHeight.ext fun x => congrFun
      (f.1.continuous.ext_on (denseRange_denseSeq Plane) g.1.continuous
        (by rintro _ ⟨i, rfl⟩; exact congrFun hfg i)) x)

end KPZ.HelfferSjostrand.Energy
