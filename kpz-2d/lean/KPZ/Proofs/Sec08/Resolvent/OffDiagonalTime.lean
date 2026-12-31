module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Time estimates for the reciprocal-distance bound

These bounds integrate the small-time Gaussian and the large-time exponential
from Step 2 of the proof of Lemma 8.4.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

private theorem resolvent_offTime_split {f : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ s in Ioi a, f s) = (∫⁻ s in Ioo a b, f s) + ∫⁻ s in Ioi b, f s := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← Ioc_union_Ioi_eq_Ioi hab,
    lintegral_union measurableSet_Ioi]
  exact disjoint_left.2 fun s hs₁ hs₂ => (not_lt_of_ge hs₁.2) hs₂

private theorem resolvent_offTime_early {d : ℝ} (hd : 0 < d) :
    (∫⁻ s in Ioo 0 (d ^ 2), ENNReal.ofReal (s ^ (-(1 / 2) : ℝ))) =
      ENNReal.ofReal (2 * d) := by
  have hr : -1 < (-(1 / 2) : ℝ) := by norm_num
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) volume 0 (d ^ 2) :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 (d ^ 2))] (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg hs.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self) hn,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (sq_nonneg d),
    integral_rpow (Or.inl hr)]
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hd.le]
  congr 1
  ring

private theorem resolvent_offTime_late {d : ℝ} (hd : 0 < d) :
    (∫⁻ s in Ioi (d ^ 2), ENNReal.ofReal (s ^ (-(3 / 2) : ℝ))) =
      ENNReal.ofReal (2 / d) := by
  have hr : (-(3 / 2) : ℝ) < -1 := by norm_num
  have hd₂ : 0 < d ^ 2 := by positivity
  have hi := integrableOn_Ioi_rpow_of_lt hr hd₂
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (d ^ 2))] (fun s : ℝ => s ^ (-(3 / 2) : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact Real.rpow_nonneg (hd₂.trans hs).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ioi_rpow_of_lt hr hd₂]
  rw [show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num,
    Real.rpow_neg (sq_nonneg d), ← Real.sqrt_eq_rpow, Real.sqrt_sq hd.le]
  congr 1
  ring

private theorem resolvent_offTime_exp :
    (∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-s))) ≤ 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 1)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by norm_num))

public theorem resolvent_offTime_cutoff {f : ℝ → ℝ≥0∞} {d A B : ℝ}
    (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ ENNReal.ofReal (A * s ^ (-(3 / 2) : ℝ)))
    (hcut : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ ENNReal.ofReal (A / d ^ 2 * s ^ (-(1 / 2) : ℝ)))
    (hbig : ∀ s > 1, f s ≤ ENNReal.ofReal (B * Real.exp (-s))) :
    (∫⁻ s in Ioi 0, f s) ≤ ENNReal.ofReal (4 * A / d + B) := by
  let c := min (d ^ 2) 1
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  have hc₁ : c ≤ 1 := min_le_right _ _
  have hcd : c ≤ d ^ 2 := min_le_left _ _
  rw [resolvent_offTime_split zero_le_one]
  have hearly : (∫⁻ s in Ioo 0 c, f s) ≤ ENNReal.ofReal (2 * A / d) := by
    have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(1 / 2) : ℝ))) := by fun_prop
    calc
      _ ≤ ∫⁻ s in Ioo 0 c, ENNReal.ofReal (A / d ^ 2 * s ^ (-(1 / 2) : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hcut s ⟨hs.1, hs.2.trans_le hc₁⟩
      _ ≤ ∫⁻ s in Ioo 0 (d ^ 2), ENNReal.ofReal (A / d ^ 2 * s ^ (-(1 / 2) : ℝ)) :=
        lintegral_mono' (Measure.restrict_mono (Ioo_subset_Ioo_right hcd) le_rfl) le_rfl
      _ = _ := by
        have hn : 0 ≤ A / d ^ 2 := by positivity
        simp_rw [ENNReal.ofReal_mul hn]
        rw [lintegral_const_mul _ hm, resolvent_offTime_early hd, ← ENNReal.ofReal_mul hn]
        congr 1
        field_simp
  have hmid : (∫⁻ s in Ioo c 1, f s) ≤ ENNReal.ofReal (2 * A / d) := by
    by_cases h : d ^ 2 ≤ 1
    · have hce : c = d ^ 2 := min_eq_left h
      rw [hce]
      have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(3 / 2) : ℝ))) := by fun_prop
      calc
        _ ≤ ∫⁻ s in Ioo (d ^ 2) 1, ENNReal.ofReal (A * s ^ (-(3 / 2) : ℝ)) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact hsmall s ⟨(show 0 < d ^ 2 by positivity).trans hs.1, hs.2⟩
        _ ≤ ∫⁻ s in Ioi (d ^ 2), ENNReal.ofReal (A * s ^ (-(3 / 2) : ℝ)) :=
          lintegral_mono' (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) le_rfl
        _ = _ := by
          simp_rw [ENNReal.ofReal_mul hA]
          rw [lintegral_const_mul _ hm, resolvent_offTime_late hd, ← ENNReal.ofReal_mul hA]
          congr 1
          ring
    · have hce : c = 1 := min_eq_right (not_le.mp h).le
      simp only [hce, Ioo_self, Measure.restrict_empty, lintegral_zero_measure, zero_le]
  have hlast : (∫⁻ s in Ioi 1, f s) ≤ ENNReal.ofReal B := by
    have hm : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) := by fun_prop
    calc
      _ ≤ ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (B * Real.exp (-s)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact hbig s hs
      _ ≤ _ := by
        simp_rw [ENNReal.ofReal_mul hB]
        rw [lintegral_const_mul _ hm]
        simpa only [mul_one] using mul_le_mul' (le_rfl (a := ENNReal.ofReal B)) resolvent_offTime_exp
  have hsplit : (∫⁻ s in Ioo 0 1, f s) = (∫⁻ s in Ioo 0 c, f s) + ∫⁻ s in Ioo c 1, f s := by
    rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc,
      ← Ioc_union_Ioc_eq_Ioc hc.le hc₁, lintegral_union measurableSet_Ioc]
    exact disjoint_left.2 fun s hs₁ hs₂ => (not_lt_of_ge hs₁.2) hs₂.1
  rw [hsplit]
  exact (add_le_add (add_le_add hearly hmid) hlast).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) hB]
    congr 1
    ring)

public theorem resolvent_offTime_gaussian {f : ℝ → ℝ≥0∞} {r A B : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤
      ENNReal.ofReal (A * s ^ (-(3 / 2) : ℝ) * Real.exp (-r ^ 2 / (8 * s))))
    (hbig : ∀ s > 1, f s ≤ ENNReal.ofReal (B * Real.exp (-s))) :
    (∫⁻ s in Ioi 0, f s) ≤ ENNReal.ofReal (32 * A / r + B) := by
  have he (s : ℝ) (hs : 0 < s) : Real.exp (-r ^ 2 / (8 * s)) ≤ 8 * s / r ^ 2 := by
    have hu : 0 < r ^ 2 / (8 * s) := by positivity
    have h := Real.add_one_le_exp (r ^ 2 / (8 * s))
    rw [neg_div, Real.exp_neg]
    rw [← inv_div (r ^ 2) (8 * s)]
    exact inv_anti₀ hu (by linarith)
  refine (resolvent_offTime_cutoff (d := r) (A := 8 * A) hr (by positivity) hB ?_ ?_ hbig).trans_eq ?_
  · intro s hs
    have he₁ : Real.exp (-r ^ 2 / (8 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by have := hs.1; positivity))
    have hz : 0 ≤ s ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hs.1.le _
    refine (hsmall s hs).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ A * s ^ (-(3 / 2) : ℝ) * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr; linarith
  · intro s hs
    refine (hsmall s hs).trans (ENNReal.ofReal_le_ofReal ?_)
    have hz : 0 ≤ s ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hs.1.le _
    have hp : s ^ (-(3 / 2) : ℝ) * s = s ^ (-(1 / 2) : ℝ) := by
      calc
        _ = s ^ (-(3 / 2) : ℝ) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hs.1]; norm_num
    calc
      _ ≤ A * s ^ (-(3 / 2) : ℝ) * (8 * s / r ^ 2) := by gcongr; exact he s hs.1
      _ = 8 * A / r ^ 2 * (s ^ (-(3 / 2) : ℝ) * s) := by ring
      _ = _ := by rw [hp]
  · congr 1
    ring

end KPZ
