module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Summing the local interpolation estimates

An interval-additive error bounded by the step length times its square root
vanishes on the full time interval.
-/

open Filter MeasureTheory
open scoped Topology

namespace KPZ.Foundations.InterpolationProof

/-- Subdivide an interval into equal steps and pass to the limit in the
bound on the difference of the expected functional and the drift integral. -/
public theorem partition_identity {T : ℝ} (hT : 0 ≤ T) (f g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 T) (C : ℝ)
    (hstep : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      |f t - f s - ∫ r in s..t, g r| ≤ C * (t - s) * Real.sqrt (t - s)) :
    f T = f 0 + ∫ r in 0..T, g r := by
  let F (t : ℝ) := f t - ∫ r in 0..t, g r
  have hadd {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      F t - F s = f t - f s - ∫ r in s..t, g r := by
    have hsI := hg.mono_set (Set.uIcc_of_le hs ▸ Set.uIcc_of_le hT ▸
      Set.Icc_subset_Icc_right (hst.trans ht))
    have hstI := hg.mono_set (Set.uIcc_of_le hst ▸ Set.uIcc_of_le hT ▸
      Set.Icc_subset_Icc hs ht)
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals hsI hstI]
    ring
  have hbound (n : ℕ) :
      |F T - F 0| ≤ C * T * Real.sqrt (T / (n + 1 : ℝ)) := by
    let N := n + 1
    let δ := T / (N : ℝ)
    have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hδ : 0 ≤ δ := div_nonneg hT hN.le
    have hTN : (N : ℝ) * δ = T := by
      dsimp [δ]
      field_simp
    have hb (m : ℕ) (hm : m ≤ N) : |F ((m : ℝ) * δ) - F 0| ≤
        (m : ℝ) * (C * δ * Real.sqrt δ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        let s : ℝ := (m : ℝ) * δ
        let t : ℝ := (m + 1 : ℕ) * δ
        have hsd : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hδ
        have htδ : t - s = δ := by dsimp [s, t]; push_cast; ring
        have hst : s ≤ t := sub_nonneg.mp (htδ.symm ▸ hδ)
        have htT : t ≤ T := by
          rw [← hTN]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hδ
        have h := hstep s t hsd hst htT
        rw [← hadd hsd hst htT, htδ] at h
        calc
          _ = |(F t - F s) + (F s - F 0)| := by congr 1; ring
          _ ≤ |F t - F s| + |F s - F 0| := abs_add_le _ _
          _ ≤ C * δ * Real.sqrt δ + m * (C * δ * Real.sqrt δ) :=
            add_le_add h (ih (Nat.le_of_succ_le hm))
          _ = _ := by push_cast; ring
    calc
      _ ≤ (N : ℝ) * (C * δ * Real.sqrt δ) := hTN ▸ hb N le_rfl
      _ = _ := by
        rw [show (N : ℝ) * (C * δ * Real.sqrt δ) =
          C * ((N : ℝ) * δ) * Real.sqrt δ by ring, hTN]
        simp only [δ, N, Nat.cast_add, Nat.cast_one]
  have hlim : Tendsto (fun n : ℕ => C * T * Real.sqrt (T / (n + 1 : ℝ))) atTop (𝓝 0) := by
    have hd := (tendsto_const_nhds (x := T)).div_atTop
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hd)
  have he : |F T - F 0| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
  have hzero := abs_eq_zero.mp (le_antisymm he (abs_nonneg _))
  unfold F at hzero
  rw [intervalIntegral.integral_same, sub_zero] at hzero
  linarith

end KPZ.Foundations.InterpolationProof
