module

public import SigmaModel.Proofs.Mob.TrialGradient.Moments

/-! Individual bounds from finite average chord moments (L7922). -/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.MobTrialGradientProof

/-- A bound on the average of nonnegative chord lengths bounds each chord
at a cost of the cardinality of the finite set. -/
theorem single_chord_moment {Ω I E : Type} [MeasurableSpace Ω] [Fintype I]
    [Nonempty I] [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ≥0}
    {u : I → Ω → E} {v : Ω → E} (hu : ∀ i, StronglyMeasurable (u i))
    (hv : StronglyMeasurable v) {C : ℝ}
    (havg : SpinLpLe μ p (fun q => average fun i => ‖u i q - v q‖) C) (i : I) :
    SpinLpLe μ p (u i - v) ((Fintype.card I : ℝ)*C) := by
  have hscaled := havg.smul (Fintype.card I : ℝ)
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at hscaled
  refine hscaled.of_pointwise ((hu i).sub hv) (fun q => ?_)
  have hsum : ‖u i q - v q‖ ≤ ∑ j : I, ‖u j q - v q‖ :=
    Finset.single_le_sum (f := fun j => ‖u j q - v q‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  change ‖u i q - v q‖ ≤ ‖(Fintype.card I : ℝ) *
    ((Fintype.card I : ℝ)⁻¹ * ∑ j, ‖u j q - v q‖)‖
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (Fintype.card I : ℝ) ≠ 0),
    one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact hsum

end SigmaModel.MobTrialGradientProof
