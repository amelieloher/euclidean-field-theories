module

public import KPZ.Statements.Sec09a.Tails
import Mathlib.MeasureTheory.Measure.Real
import KPZ.Proofs.Sec09a.Tails

/-!
# From a large-deviation bound to the profile bound

The application of the normal-score lemma in
Step 1 of the proof of Lemma 9.15.
-/

open MeasureTheory ProbabilityTheory Set

namespace KPZ.Room

private theorem abs_tail_le_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (m u : ℝ) :
    P.real {ω | u < |Y ω - m|} ≤
      P.real {ω | Y ω ≤ m - u} + P.real {ω | m + u < Y ω} := by
  refine (measureReal_mono (μ := P) (s₂ := {ω | Y ω ≤ m - u} ∪ {ω | m + u < Y ω}) ?_).trans
    (measureReal_union_le _ _)
  intro ω hω
  change u < |Y ω - m| at hω
  rcases lt_abs.mp hω with h | h
  · exact Or.inr (by change m + u < Y ω; linarith)
  · exact Or.inl (by change Y ω ≤ m - u; linarith)

/-- A one-sided exponential bound starting at one scale above the median
implies the two-sided profile bound at all scales. -/
public theorem profile_tail_of_normalScore {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g)
    (hcdf : ∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x))
    {m B Q : ℝ} (hm₁ : 1 / 2 ≤ P.real {ω | Y ω ≤ m})
    (hm₂ : 1 / 2 ≤ P.real {ω | m ≤ Y ω}) (hB : 0 < B) (hQ : 4 ≤ Q)
    (htail : ∀ z : ℝ, 1 ≤ z → P.real {ω | m + z * B < Y ω} ≤ Real.exp (-(Q * z))) :
    ∀ z : ℝ, 0 ≤ z →
      P.real {ω | z * B < |Y ω - m|} ≤ 2 * Real.exp (-(Q / 2 * min (z ^ 2) z)) := by
  have ht := htail 1 le_rfl
  rw [one_mul, mul_one] at ht
  obtain ⟨hleft, hright⟩ := normalScore_partB Ω P Y hY g hg hcdf m hm₁ hm₂ B Q hB hQ ht
  intro z hz
  have hQ₀ : 0 ≤ Q := by linarith
  have hleft' : P.real {ω | Y ω ≤ m - z * B} ≤ Real.exp (-(Q / 2 * min (z ^ 2) z)) :=
    (hleft z hz).trans (Real.exp_le_exp.mpr (by nlinarith [min_le_left (z ^ 2) z]))
  have hright' : P.real {ω | m + z * B < Y ω} ≤ Real.exp (-(Q / 2 * min (z ^ 2) z)) := by
    by_cases hz₁ : z ≤ 1
    · exact (hright z hz hz₁).trans (Real.exp_le_exp.mpr (by nlinarith [min_le_left (z ^ 2) z]))
    · exact (htail z (le_of_not_ge hz₁)).trans
        (Real.exp_le_exp.mpr (by nlinarith [min_le_right (z ^ 2) z]))
  exact (abs_tail_le_sum Y m (z * B)).trans (by linarith)

end KPZ.Room
