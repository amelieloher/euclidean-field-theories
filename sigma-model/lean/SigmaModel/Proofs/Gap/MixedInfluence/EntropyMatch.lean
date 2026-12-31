module

public import SigmaModel.Statements.Gap.Trials
import SigmaModel.Proofs.Gap.MixedInfluence.BretagnolleHuber
import SigmaModel.Proofs.Gap.ConditionalDensity.Proof

/-!
# `GapEntropyMatch`

P2:L5937–5944: small relative entropy of the two prescribed marginals gives them a common mass.
This is the Bretagnolle–Huber inequality for the two probability laws.
-/

public section

open MeasureTheory

namespace SigmaModel

open Gap

/-- Small relative entropy gives a common mass, P2:L5937–5944. -/
theorem GapEntropyMatch.proof : GapEntropyMatch.Stmt := by
  intro X _ v C c hC hc hinc S S' T _ _ q q' e he hkl
  have hmarg : ∀ (P : v.Sites) (p : v.Array),
      IsProbabilityMeasure (marginal (v.given P p) T) := fun P p => by
    have : IsProbabilityMeasure (v.given P p) :=
      (((GapConditionalDensity.proof X v C c hC hc hinc).2.2 ∅ P
        (Finset.disjoint_empty_left _)).2 p).1
    have hr : Measurable fun (z : v.Array) (x : T) => z x :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    exact (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have := hmarg S q
  have := hmarg S' q'
  exact GapEntropyMatch.tv_le_of_klDiv_le _ _ he hkl

end SigmaModel
