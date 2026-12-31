module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
For a nonnegative conditional first variation, a longer-screen resolvent
controls the time tail at a shorter screen. This gives another route to the
cutoff in the proof of Theorem D, lines 4979 and 4985.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Phi44.Proofs.LocalApprox

/-- The exponentially weighted tail is bounded by the response with half the
screening rate. The majorizing integral is explicitly assumed integrable. -/
theorem firstVariation_tail_le {u : ℝ → ℝ} {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (hu : ∀ t > 0, 0 ≤ u t)
    (hi : IntegrableOn (fun t => Real.exp (-(s / 2) * t) * u t) (Ioi 0)) :
    IntegrableOn (fun t => Real.exp (-s * t) * u t) (Ioi T) ∧
    s * (∫ t in Ioi T, Real.exp (-s * t) * u t) ≤
      (2 * Real.exp (-(s / 2) * T)) * ((s / 2) * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(s / 2) * t) * u t) := by
  let f (t : ℝ) := Real.exp (-s * t) * u t
  let g (t : ℝ) := Real.exp (-(s / 2) * T) * (Real.exp (-(s / 2) * t) * u t)
  have hsub : Ioi T ⊆ Ioi 0 := Ioi_subset_Ioi hT
  have hig : IntegrableOn g (Ioi 0) := hi.const_mul _
  have hg (t : ℝ) (ht : t ∈ Ioi T) : f t ≤ g t := by
    dsimp [f, g]
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr ht.le)])) (hu t (hsub ht))
  have hf (t : ℝ) (ht : t ∈ Ioi T) : 0 ≤ f t :=
    mul_nonneg (Real.exp_nonneg _) (hu t (hsub ht))
  have hm : AEStronglyMeasurable f (volume.restrict (Ioi T)) := by
    have he : f = fun t => Real.exp (-(s / 2) * t) * (Real.exp (-(s / 2) * t) * u t) := by
      funext t
      dsimp [f]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [he]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (hi.mono_set hsub).aestronglyMeasurable
  have he : IntegrableOn f (Ioi T) := (hig.mono_set hsub).mono' hm
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => by
      rw [Real.norm_of_nonneg (hf t ht)]
      exact hg t ht))
  refine ⟨he, ?_⟩
  have hfg := setIntegral_mono_on he (hig.mono_set hsub) measurableSet_Ioi hg
  have hg' := setIntegral_mono_set hig
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => by
      dsimp [g]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hu t ht))))
    (Eventually.of_forall hsub)
  refine (mul_le_mul_of_nonneg_left (hfg.trans hg') hs.le).trans_eq ?_
  simp only [g, integral_const_mul]
  ring

end Phi44.Proofs.LocalApprox
