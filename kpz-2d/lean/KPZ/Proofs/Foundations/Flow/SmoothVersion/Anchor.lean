module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# An integral kernel for the coordinate increment from zero

The atom at zero accounts for the anchor value. The positive density off the atom
allows every bounded interval to be handled in the same finite measure space.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.SmoothVersion

private noncomputable def density (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-|t|))

private theorem measurable_density : Measurable density := by
  unfold density
  fun_prop

private instance : IsFiniteMeasure (volume.withDensity density) := by
  apply isFiniteMeasure_withDensity
  have hi : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨(integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic,
      (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi⟩
    · intro t ht
      simp only [abs_of_nonpos ht, neg_neg]
    · intro t ht
      simp only [abs_of_nonneg (le_of_lt ht)]
  simpa only [density, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)] using
    (ENNReal.ofReal_ne_top : ENNReal.ofReal (∫ t : ℝ, Real.exp (-|t|)) ≠ ⊤)

/-- The finite measure used to combine the anchor and interval integrals. -/
public noncomputable def anchorMeasure : Measure ℝ :=
  Measure.dirac 0 + volume.withDensity density

public instance : IsFiniteMeasure anchorMeasure := by
  unfold anchorMeasure
  infer_instance

private noncomputable def step (t z : ℝ) : ℝ :=
  if t ≤ z then 1 else 0

/-- Weight for the evaluation at zero and the oriented integral from zero to the endpoint. -/
public noncomputable def anchorWeight (z t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.exp |t| * (step t z - step t 0)

public theorem measurable_anchorWeight : Measurable (Function.uncurry anchorWeight) := by
  have hs : Measurable fun v : ℝ × ℝ => step v.2 v.1 :=
    measurable_const.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
  have ht : Measurable fun v : ℝ × ℝ => step v.2 0 :=
    measurable_const.ite (measurableSet_le measurable_snd measurable_const) measurable_const
  exact measurable_const.ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((Real.continuous_exp.comp (continuous_abs.comp continuous_snd)).measurable.mul (hs.sub ht))

public theorem abs_anchorWeight_le {R z : ℝ} (hR : 0 ≤ R) (hz : |z| ≤ R) (t : ℝ) :
    |anchorWeight z t| ≤ Real.exp R := by
  by_cases ht : t = 0
  · simpa only [anchorWeight, ite_eq_left ht, abs_one] using Real.one_le_exp hR
  simp only [anchorWeight, ite_eq_right ht, step]
  split <;> rename_i htz <;> split <;> rename_i ht0
  · simpa only [sub_self, mul_zero, abs_zero] using (Real.exp_pos R).le
  · have hb : |t| ≤ |z| := by
      rw [abs_of_pos (lt_of_not_ge ht0), abs_of_nonneg ((lt_of_not_ge ht0).le.trans htz)]
      exact htz
    simpa using Real.exp_le_exp.mpr (hb.trans hz)
  · have hb : |t| ≤ |z| := by
      rw [abs_of_nonpos ht0, abs_of_nonpos ((lt_of_not_ge htz).le.trans ht0)]
      exact neg_le_neg (lt_of_not_ge htz).le
    simpa using Real.exp_le_exp.mpr (hb.trans hz)
  · simpa only [sub_self, mul_zero, abs_zero] using (Real.exp_pos R).le

private theorem ae_ne_point (z : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ z := by
  rw [ae_iff]
  simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton z

public theorem ae_continuousAt_anchorWeight (z : ℝ) :
    ∀ᵐ t ∂anchorMeasure, ContinuousAt (fun y => anchorWeight y t) z := by
  have hc : ∀ t, t = 0 ∨ t ≠ z → ContinuousAt (fun y => anchorWeight y t) z := by
    intro t ht
    rcases ht with rfl | htz
    · simp [anchorWeight, continuousAt_const]
    by_cases h : t = 0
    · simp [anchorWeight, h, continuousAt_const]
    rcases lt_or_gt_of_ne htz with hlt | hgt
    · apply (continuousAt_const (y := anchorWeight z t)).congr
      filter_upwards [Ioi_mem_nhds hlt] with y hy
      simp only [anchorWeight, ite_eq_right h, step, ite_eq_left hlt.le, ite_eq_left (show t ≤ y from hy.le)]
    · apply (continuousAt_const (y := anchorWeight z t)).congr
      filter_upwards [Iio_mem_nhds hgt] with y hy
      simp only [anchorWeight, ite_eq_right h, step, ite_eq_right (not_le_of_gt hgt),
        ite_eq_right (show ¬t ≤ y from not_le_of_gt hy)]
  unfold anchorMeasure
  rw [ae_add_measure_iff]
  refine ⟨?_, ?_⟩
  · rw [ae_dirac_eq]
    exact hc 0 (Or.inl rfl)
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_ne_point z).mono fun t ht => hc t (Or.inr ht)

private theorem integral_step_sub (z : ℝ) (g : ℝ → ℝ) :
    (∫ t, (step t z - step t 0) * g t) = ∫ t in (0 : ℝ)..z, g t := by
  by_cases hz : 0 ≤ z
  · rw [intervalIntegral.integral_of_le hz, ← integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases h : t ≤ 0
    · simp [step, h, h.trans hz]
    · by_cases ht : t ≤ z
      · simp [step, h, ht, indicator_of_mem (show t ∈ Ioc 0 z from ⟨lt_of_not_ge h, ht⟩)]
      · simp [step, h, ht]
  · have hz' := (lt_of_not_ge hz).le
    rw [intervalIntegral.integral_of_ge hz', ← integral_indicator measurableSet_Ioc, ← integral_neg]
    congr 1
    ext t
    by_cases h : t ≤ z
    · simp [step, h, h.trans hz']
    · by_cases ht : t ≤ 0
      · simp [step, h, ht, indicator_of_mem (show t ∈ Ioc z 0 from ⟨lt_of_not_ge h, ht⟩)]
      · simp [step, h, ht]

/-- Applying the kernel recovers the anchor value plus the oriented increment. -/
public theorem integral_anchorWeight (z : ℝ) (f : ℝ → ℝ)
    (hf : Integrable (fun t => anchorWeight z t * f t) anchorMeasure) :
    (∫ t, anchorWeight z t * f t ∂anchorMeasure) =
      f 0 + ∫ t in (0 : ℝ)..z, f t := by
  unfold anchorMeasure at hf
  have hi := integrable_add_measure.mp hf
  unfold anchorMeasure
  rw [integral_add_measure hi.1 hi.2, integral_dirac,
    integral_withDensity_eq_integral_toReal_smul measurable_density
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [anchorWeight, eq_self, ite_true, one_mul]
  congr 1
  rw [← integral_step_sub]
  apply integral_congr_ae
  filter_upwards [ae_ne_point (0 : ℝ)] with t ht
  simp only [ite_eq_right ht, density, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end KPZ.Foundations.SmoothVersion
