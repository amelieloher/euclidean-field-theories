module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Minkowski's inequality for countable series, used at L7991. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.FieldObserved

/-- A countable pointwise convergent series has the sum of the individual
extended Lp norms as an upper bound. -/
theorem eLpNorm_tsum_le {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Countable ι]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ι → Ω → E)
    (hf : ∀ i, Measurable (f i)) (hs : ∀ q, Summable (fun i => f i q)) :
    eLpNorm (fun q => ∑' i, f i q) p μ ≤ ∑' i, eLpNorm (f i) p μ := by
  classical
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun s : Finset ι => ∑ i ∈ s, f i)
  · exact Eventually.of_forall fun s =>
      (eLpNorm_sum_le hp).trans (ENNReal.sum_le_tsum s)
  · intro s
    rw [show (∑ i ∈ s, f i) = (fun q => ∑ i ∈ s, f i q) from
      funext fun q => Finset.sum_apply q s f]
    exact (Finset.measurable_sum s fun i _ => hf i).aestronglyMeasurable
  · exact (Measurable.tsum hf).aestronglyMeasurable
  · exact Eventually.of_forall fun q => by
      simp only [Finset.sum_apply]
      exact (hs q).hasSum

end SigmaModel.FieldObserved
