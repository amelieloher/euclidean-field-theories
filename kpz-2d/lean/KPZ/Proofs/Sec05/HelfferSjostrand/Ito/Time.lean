module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From right derivatives to derivatives on the closed interval for (2.4)
-/

open Filter MeasureTheory Set
open scoped Topology

namespace KPZ.Foundations.ItoMean

/-- A continuous right derivative gives the derivative within the full interval. -/
public theorem derivative_of_right {F A : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ContinuousOn F (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T))
    (hr : ∀ s ∈ Ico 0 T, HasDerivWithinAt F (A s) (Ioi s) s) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt F (A t) (Icc 0 T) t := by
  let c (t : ℝ) := max 0 (min T t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hm (t : ℝ) : c t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : c t = t := by
    simp [c, min_eq_right ht.2, max_eq_right ht.1]
  let A' := A ∘ c
  have hA' : Continuous A' := hA.comp_continuous hc hm
  have hrep (t : ℝ) (ht : t ∈ Icc 0 T) :
      F t = F 0 + ∫ r in 0..t, A' r := by
    have hh : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hF.mono hh) (fun s hs => hr s ⟨hs.1.le, hs.2.trans_le ht.2⟩)
      ((hA.mono hh).intervalIntegrable_of_Icc ht.1)
    have hcong : (∫ r in 0..t, A' r) = ∫ r in 0..t, A r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun r hr' => congrArg A (he r (hh hr'))
    rw [hcong, hi]
    ring
  intro t ht
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hA'.intervalIntegrable 0 t) hA'.stronglyMeasurable.stronglyMeasurableAtFilter
    hA'.continuousAt
  have hd' := (hd.const_add (F 0)).hasDerivWithinAt (s := Icc 0 T)
  change HasDerivWithinAt _ (A (c t)) _ _ at hd'
  rw [he t ht] at hd'
  exact hd'.congr hrep (hrep t ht)

end KPZ.Foundations.ItoMean
