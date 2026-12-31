module

public import Phi44.Statements.Foundations.P1b.Walk
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Finite positive comparison and scalar integration for the walk equations. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.Walk

/-- A finite system with nonnegative couplings preserves nonnegativity. -/
theorem nonneg_of_system {I : Type*} [Fintype I] (A : I → I → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (c w d : ℝ → I → ℝ) (C : ℝ)
    (hC : ∀ s i, 0 ≤ s → (∑ j, A i j) + c s i < C)
    (h₀ : ∀ i, 0 ≤ w 0 i)
    (hd : ∀ s i, 0 ≤ s → HasDerivWithinAt (fun r => w r i) (d s i) (Ici 0) s)
    (hle : ∀ s i, 0 ≤ s → (∑ j, A i j * w s j) + c s i * w s i ≤ d s i)
    {t : ℝ} (ht : 0 ≤ t) (i : I) : 0 ≤ w t i := by
  classical
  by_contra! hneg
  let f (s : ℝ) (j : I) := Real.exp (-C * s) * w s j
  have hf s j (hs : 0 ≤ s) : HasDerivWithinAt (fun r => f r j)
      ((-C * Real.exp (-C * s)) * w s j + Real.exp (-C * s) * d s j) (Ici 0) s := by
    exact ((((hasDerivAt_id s).const_mul (-C)).exp).hasDerivWithinAt.mul (hd s j hs)).congr_deriv
      (by simp [mul_comm])
  have hex j : ∃ s ∈ Icc 0 t, IsMinOn (fun r => f r j) (Icc 0 t) s :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, ht⟩
      (fun r hr => (hf r j hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
  choose u hu hmin using hex
  let : Nonempty I := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_min (fun j => f (u j) j)
  let s := u j
  have hglobal (r : ℝ) (hr : r ∈ Icc 0 t) (k : I) : f s j ≤ f r k :=
    (hj k).trans (hmin k hr)
  have hfs : f s j < 0 :=
    (hglobal t ⟨ht, le_rfl⟩ i).trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)
  have hs : s ∈ Icc 0 t := hu j
  have hspos : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro h
    have : 0 ≤ f s j := by rw [← h]; exact mul_nonneg (Real.exp_pos _).le (h₀ j)
    exact (not_lt_of_ge this) hfs
  have hleft : HasDerivWithinAt (fun r => f r j)
      ((-C * Real.exp (-C * s)) * w s j + Real.exp (-C * s) * d s j) (Iio s) s :=
    (hf s j hs.1).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT hspos) (fun _ hr => hr.1.le))
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : s ∉ Iio s)).mp hleft
  have hder : (-C * Real.exp (-C * s)) * w s j + Real.exp (-C * s) * d s j ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hspos] with r hr
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hglobal r ⟨hr.1.le, hr.2.le.trans hs.2⟩ j)) (sub_nonpos.mpr hr.2.le)
  have hineq : (∑ k, A j k * f s k) + (c s j - C) * f s j ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left (hle s j hs.1) (Real.exp_pos (-C * s)).le
    simp only [f] at h ⊢
    rw [mul_add, Finset.mul_sum] at h
    calc
      _ = (∑ k, Real.exp (-C * s) * (A j k * w s k)) +
          Real.exp (-C * s) * (c s j * w s j) -
            C * (Real.exp (-C * s) * w s j) := by
              rw [show (∑ k, A j k * (Real.exp (-C * s) * w s k)) =
                ∑ k, Real.exp (-C * s) * (A j k * w s k) from
                  Finset.sum_congr rfl fun _ _ => by ring]
              ring
      _ ≤ _ := by linarith only [h, hder]
  have hsum : (∑ k, A j k) * f s j ≤ ∑ k, A j k * f s k := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hglobal s hs k) (hA j k)
  have := mul_pos_of_neg_of_neg (sub_neg.mpr (hC s j hs.1)) hfs
  linarith only [this, hsum, hineq]

/-- Integrating a right-derivative inequality against an integrating factor. -/
theorem le_exp_mul_of_right_deriv {f d q : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Ici 0)) (hq : ContinuousOn q (Ici 0))
    (hd : ∀ s, 0 ≤ s → HasDerivWithinAt f (d s) (Ici s) s)
    (hle : ∀ s, 0 ≤ s → d s ≤ a * f s + q s) :
    f t ≤ Real.exp (a * t) * (f 0 + ∫ s in (0 : ℝ)..t, Real.exp (-a * s) * q s) := by
  let g (s : ℝ) := Real.exp (-a * s) * f s
  let p (s : ℝ) := Real.exp (-a * s) * q s
  have hp : ContinuousOn p (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hq
  let P (r : ℝ) := ∫ s in (0 : ℝ)..r, p s
  have hP s (hs : 0 ≤ s) : HasDerivWithinAt P (p s) (Ici s) s := by
    have hsub : Ioi s ⊆ Ici (0 : ℝ) := fun _ h => hs.trans h.le
    apply intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi s)
    · exact (hp.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable
    · exact (hp.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi _
    · exact (hp s hs).mono hsub
  have hgoal : g t ≤ g 0 + P t := by
    apply image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f' := fun s => (-a * Real.exp (-a * s)) * f s + Real.exp (-a * s) * d s)
      (B := fun s => g 0 + P s) (B' := p)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hf).mono Icc_subset_Ici_self
    · intro s hs
      exact ((((hasDerivAt_id s).const_mul (-a)).exp).hasDerivWithinAt.mul
        (hd s hs.1)).congr_deriv (by simp [mul_comm])
    · simp [P]
    · apply continuousOn_const.add
      simpa only [uIcc_of_le ht] using
        (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
          (f := p) (μ := volume) (by
            rw [uIcc_of_le ht]
            exact (hp.mono Icc_subset_Ici_self).integrableOn_Icc))
    · intro s hs
      exact (hP s hs.1).const_add _
    · intro s hs
      have h := mul_le_mul_of_nonneg_left (hle s hs.1) (Real.exp_pos (-a * s)).le
      dsimp [p]
      linarith only [h]
    · exact ⟨ht, le_rfl⟩
  have h := mul_le_mul_of_nonneg_left hgoal (Real.exp_pos (a * t)).le
  change Real.exp (a * t) * (Real.exp (-a * t) * f t) ≤ _ at h
  rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring,
    Real.exp_zero, one_mul] at h
  simpa [g, P, p] using h

/-- The absolute value admits a right derivative, including at a zero of its argument. -/
theorem abs_right_deriv {f : ℝ → ℝ} {a s : ℝ}
    (h : HasDerivWithinAt f a (Ici s) s) :
    HasDerivWithinAt (fun r => |f r|) (if 0 < f s then a else if f s < 0 then -a else |a|)
      (Ici s) s := by
  by_cases hp : 0 < f s
  · rw [ite_eq_left hp]
    simpa using h.hasFDerivWithinAt.abs_of_pos hp |>.hasDerivWithinAt
  by_cases hn : f s < 0
  · rw [ite_eq_right hp, ite_eq_left hn]
    simpa using h.hasFDerivWithinAt.abs_of_neg hn |>.hasDerivWithinAt
  have hz : f s = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  rw [ite_eq_right hp, ite_eq_right hn, hasDerivWithinAt_iff_tendsto_slope] at ⊢
  have hi : Ici s \ {s} = Ioi s := by ext r; simp [lt_iff_le_and_ne]
  rw [hi]
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp h
  rw [hi] at hlim
  refine hlim.abs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [slope_def_field, hz, sub_zero, abs_zero, abs_div,
    abs_of_pos (sub_pos.mpr (mem_Ioi.mp hr))]

end Phi44.Proofs.Walk
