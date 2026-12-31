module

public import SigmaModel.Statements.Range.Time
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! RelaxTimeIntegral (P2:L6621–6631).
-/

public section

open MeasureTheory Set

namespace SigmaModel

theorem RelaxTimeIntegral.proof : RelaxTimeIntegral.Stmt := by
  intro d T b c C hd hT hb hc hC f hf h0 ha hdec hlo hup
  have hfT : f T ≤ C * b := by
    have h1 : ∫ t in (0 : ℝ)..T, f T ≤ ∫ t in (0 : ℝ)..T, f t :=
      intervalIntegral.integral_mono_on hT.le (by simp) (hf.intervalIntegrable _ _)
        fun t ht => ha ht.2
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have : T * f T ≤ T * (C * b) := by linarith [h1.trans hup]
    exact le_of_mul_le_mul_left this hT
  have hexpint : IntegrableOn (fun t => f T * Real.exp d * Real.exp (-(d / T) * t))
      (Ioi T) :=
    (integrableOn_exp_mul_Ioi (by have := div_pos hd hT; linarith) T).const_mul _
  have hb1 : ∀ t, T ≤ t → f t ≤ f T * Real.exp d * Real.exp (-(d / T) * t) := by
    intro t ht
    refine (hdec T t hT.le ht).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
  have hint2 : IntegrableOn f (Ioi T) := by
    refine hexpint.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]
    exact hb1 t (le_of_lt ht)
  have hint1 : IntegrableOn f (Ioc 0 T) := (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hunion : Ioc 0 T ∪ Ioi T = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hT.le
  have hint : IntegrableOn f (Ioi 0) := by rw [← hunion]; exact hint1.union hint2
  have hsplit : ∫ t in Ioi (0 : ℝ), f t =
      (∫ t in (0 : ℝ)..T, f t) + ∫ t in Ioi T, f t := by
    have hdj : Disjoint (Ioc 0 T) (Ioi T) := Set.disjoint_left.2 fun x h h' => not_lt.2 h.2 h'
    rw [← hunion, setIntegral_union hdj measurableSet_Ioi hint1 hint2,
      intervalIntegral.integral_of_le hT.le]
  have htail0 : 0 ≤ ∫ t in Ioi T, f t := setIntegral_nonneg measurableSet_Ioi fun t _ => h0 t
  have htail : ∫ t in Ioi T, f t ≤ C * d⁻¹ * (T * b) := by
    have h1 : ∫ t in Ioi T, f t ≤
        ∫ t in Ioi T, f T * Real.exp d * Real.exp (-(d / T) * t) :=
      setIntegral_mono_on hint2 hexpint measurableSet_Ioi fun t ht => hb1 t (le_of_lt ht)
    rw [integral_const_mul, integral_exp_mul_Ioi (by have := div_pos hd hT; linarith)] at h1
    have h2 : f T * Real.exp d * (-Real.exp (-(d / T) * T) / -(d / T)) = f T * (T / d) := by
      have : -(d / T) * T = -d := by field_simp
      rw [this, Real.exp_neg]; field_simp
    rw [h2] at h1
    calc _ ≤ f T * (T / d) := h1
      _ ≤ C * b * (T / d) := by gcongr
      _ = _ := by field_simp
  refine ⟨fun t ht => ⟨h0 t, ?_⟩, hint, ?_, ?_⟩
  · refine (hb1 t ht).trans ?_
    have : -(d / T) * t = -(d * t / T) := by ring
    rw [this]
    calc _ ≤ C * b * Real.exp d * Real.exp (-(d * t / T)) := by gcongr
      _ = _ := by ring
  · rw [hsplit]; linarith
  · rw [hsplit]
    have : C * (1 + d⁻¹) * (T * b) = C * (T * b) + C * d⁻¹ * (T * b) := by ring
    linarith

end SigmaModel
