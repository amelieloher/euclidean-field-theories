module

public import SigmaModel.Defs.Density
public import SigmaModel.Defs.Scales
public import SigmaModel.Statements.Bg.Laws.CompactLaws

/-!
# x.s1415.planelimit (L243–L246, L6582–L6585; use L7307)

The carrier is a weak limit of periodic extensions of the square-torus laws.
The side is indexed as `R + 3`, as in `IsPlaneLimit`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel

/-- The periodic extension of the square-torus Gibbs law as a probability measure. -/
noncomputable def liftedSquareLaw {n : ℕ} (hn : 0 < n) (β : ℝ) (R : ℕ) :
    ProbabilityMeasure (Config (Site 0 0) n) := by
  letI := isProbabilityMeasure_torusLaw hn β (R + 3) (R + 3)
  have hm : Measurable (unfold : Config (Site (R + 3) (R + 3)) n → Config (Site 0 0) n) := by
    exact Measurable.of_eval (fun _ => measurable_pi_apply _)
  exact ⟨Measure.map unfold (torusLaw β (R + 3) (R + 3) n),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩

/-- Weak convergence along one cofinal dyadic subsequence, with legal sides. -/
def IsDyadicPlaneLimit {n : ℕ} (hn : 0 < n) (β : ℝ)
    (μ : ProbabilityMeasure (Config (Site 0 0) n)) : Prop :=
  ∃ R : ℕ → ℕ, StrictMono R ∧ (∀ j, IsDyadic (R j + 3)) ∧
    Tendsto (fun j => liftedSquareLaw hn β (R j)) atTop (𝓝 μ)

end SigmaModel
