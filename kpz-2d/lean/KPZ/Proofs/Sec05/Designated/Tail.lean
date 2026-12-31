module

public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moments of capped tails

The estimate in Step 3 of the proof of Proposition 5.10 comes from layer cake and
Hölder's inequality.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

private theorem lintegral_Ioo_rpow {s : ℝ} (hs : -1 < s) :
    (∫⁻ t : ℝ in Ioo 0 1, ENNReal.ofReal (t ^ s)) = ENNReal.ofReal (1 / (s + 1)) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hs
  have he : (∫ t : ℝ in (0)..1, t ^ s) = 1 / (s + 1) := by
    rw [integral_rpow (Or.inl hs), Real.one_rpow, Real.zero_rpow (by linarith : s + 1 ≠ 0),
      sub_zero]
  have hae : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 1), 0 ≤ t ^ s :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun _ ht => Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal _ hae, ← he]
  · rw [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_Ioc_eq_integral_Ioo]
  · exact hi.1.mono_set Ioo_subset_Ioc_self

/-- A capped random variable with a power-law tail has a uniform higher
moment, with the same coefficient as in the tail bound. -/
public theorem capped_power_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω) (hX₁ : ∀ ω, X ω ≤ 1)
    {p k : ℝ} (hp : 0 ≤ p) (hpk : p < k) {B : ℝ≥0∞}
    (htail : ∀ t : ℝ, 0 < t → P {ω | t < X ω} ≤ B * ENNReal.ofReal (t ^ (-p))) :
    (∫⁻ ω, ENNReal.ofReal (X ω ^ k) ∂P) ≤ B * ENNReal.ofReal (1 / (1 - p / k)) := by
  have hk : 0 < k := hp.trans_lt hpk
  have hs : -1 < -(p / k) := by
    have := (div_lt_one₀ hk).2 hpk
    linarith
  have hmeas : Measurable (fun ω => X ω ^ k) := hX.pow_const _
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun ω => Real.rpow_nonneg (hX₀ ω) _) hmeas.aemeasurable,
    ← Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 1),
    lintegral_union measurableSet_Ici (Set.disjoint_left.2 fun _ ht₁ ht₂ => ht₁.2.not_ge ht₂)]
  have hzero : (∫⁻ t : ℝ in Ici 1, P {ω | t < X ω ^ k}) = 0 := by
    rw [← lintegral_zero (μ := volume.restrict (Ici (1 : ℝ)))]
    apply lintegral_congr_ae
    refine (ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun t ht => ?_)
    have he : {ω | t < X ω ^ k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro ω hω
      exact (not_lt_of_ge ((Real.rpow_le_one (hX₀ ω) (hX₁ ω) hk.le).trans ht)) hω
    simp [he]
  rw [hzero, add_zero]
  calc
    _ ≤ ∫⁻ t : ℝ in Ioo 0 1, B * ENNReal.ofReal (t ^ (-(p / k))) := by
      apply lintegral_mono_ae
      refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
      have ht₀ : 0 < t := ht.1
      have ht' := Real.rpow_pos_of_pos ht₀ k⁻¹
      have he : {ω | t < X ω ^ k} = {ω | t ^ k⁻¹ < X ω} := by
        ext ω
        rw [mem_ofPred_eq, mem_ofPred_eq, ← Real.rpow_lt_rpow_iff ht'.le (hX₀ ω) hk,
          ← Real.rpow_mul ht₀.le, inv_mul_cancel₀ hk.ne', Real.rpow_one]
      rw [he]
      refine (htail _ ht').trans_eq ?_
      rw [← Real.rpow_mul ht₀.le]
      congr 3
      ring
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rpow hs]
      congr 3
      ring

end KPZ.Designated
