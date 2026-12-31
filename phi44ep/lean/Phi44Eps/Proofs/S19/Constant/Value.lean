module

public import Phi44Eps.Statements.S19.ConstantStatements
import Phi44Eps.Proofs.Foundations.GammaTwo.Double
import Phi44Eps.Proofs.Foundations.GammaDigits.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 19.2, the value of `γ₂`

Paper `paper/phi44eps.tex`, lines 8045–8049 and 8075–8081. The target is `upperConstantValue`. The double integral of `gammaTwoDouble` over the set
`{t₁ > 0, |t₁-1| ≤ t₂ ≤ t₁+1}` is written as an iterated integral (Fubini); the digits are `gammaTwoDigits`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

private theorem slice_le {t : ℝ} (ht : 0 < t) : |t - 1| ≤ t + 1 := abs_le.2 ⟨by linarith, by linarith⟩

theorem upperConstantValue : UpperConstant.partValue.Stmt := by
  obtain ⟨hint, hG, hval⟩ := gammaTwoDouble
  unfold UpperConstant.partValue.Stmt
  intro f
  set S : Set (ℝ × ℝ) := {t | 0 < t.1 ∧ |t.1 - 1| ≤ t.2 ∧ t.2 ≤ t.1 + 1}
  set G : ℝ × ℝ → ℝ := fun t => t.2 / (√t.1 * (1 + t.1 ^ (3 / 2 : ℝ) + t.2 ^ (3 / 2 : ℝ)) ^ 2)
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))
  have hG' : Integrable (S.indicator G) (volume.prod volume) := (integrable_indicator_iff hS).2 hG
  have hslice : (fun t₁ => ∫ t₂, S.indicator G (t₁, t₂)) = (Ioi (0 : ℝ)).indicator fun t₁ => ∫ t₂ in |t₁ - 1|..(t₁ + 1), f t₁ t₂ := by
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.2 ht), intervalIntegral.integral_of_le (slice_le ht), ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Icc |t - 1| (t + 1)
      · exact (indicator_of_mem (show (t, s) ∈ S from ⟨ht, hs⟩) G).trans (indicator_of_mem hs (f t)).symm
      · exact (indicator_of_notMem (fun h : (t, s) ∈ S => hs h.2) G).trans (indicator_of_notMem hs (f t)).symm
    · rw [indicator_of_notMem (by simpa using ht)]
      have h0 (s : ℝ) : S.indicator G (t, s) = 0 := indicator_of_notMem (fun h : (t, s) ∈ S => ht h.1) G
      simp only [h0, integral_zero]
  refine ⟨hint, fun t ht => ?_, ?_, ?_, gammaTwoDigits⟩
  · refine ContinuousOn.intervalIntegrable fun s hs => ?_
    rw [uIcc_of_le (slice_le ht)] at hs
    have hs0 : 0 ≤ s := (abs_nonneg _).trans hs.1
    have h1 := Real.sqrt_pos.2 ht
    have h2 : √t * (1 + t ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ)) ^ 2 ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt (continuousAt_id.div ?_ h2)
    exact continuousAt_const.mul ((continuousAt_const.add (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))).pow 2)
  · rw [← integrable_indicator_iff measurableSet_Ioi, ← hslice]
    exact hG'.integral_prod_left
  · rw [hval, ← integral_indicator hS, Measure.volume_eq_prod, integral_prod _ hG', hslice, integral_indicator measurableSet_Ioi]

end Phi44Eps.Proofs
