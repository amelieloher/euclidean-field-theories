module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
The planar contact weights have the finite moments used in Lemma 5.5.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ

/-- A logarithmic weight on the contact neighborhood. -/
@[expose] public noncomputable def gaussContactLog (z : Plane) : ℝ :=
  (ball 0 (3 / 4)).indicator (fun z : Plane => 1 + Real.log (1 / ‖z‖)) z

/-- The reciprocal distance weight on the contact neighborhood. -/
@[expose] public noncomputable def gaussContactInv (z : Plane) : ℝ :=
  (ball 0 (3 / 4)).indicator (fun z : Plane => ‖z‖⁻¹) z

public theorem gauss_contactLog_nonneg (z : Plane) : 0 ≤ gaussContactLog z := by
  apply indicator_nonneg _ _
  intro w hw
  have hw' : ‖w‖ < 3 / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  by_cases hn : ‖w‖ = 0
  · simp [hn]
  · have H : 1 ≤ 1 / ‖w‖ :=
      (le_div_iff₀ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hn))).2 (by linarith)
    exact add_nonneg zero_le_one (Real.log_nonneg H)

public theorem gauss_contactLog_measurable : Measurable gaussContactLog := by
  unfold gaussContactLog
  exact (measurable_const.add (Real.measurable_log.comp (measurable_const.div
    continuous_norm.measurable))).indicator measurableSet_ball

public theorem gauss_contactInv_nonneg (z : Plane) : 0 ≤ gaussContactInv z :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) z

public theorem gauss_contactInv_measurable : Measurable gaussContactInv := by
  unfold gaussContactInv
  exact continuous_norm.measurable.inv.indicator measurableSet_ball

/-- All positive integer powers of the logarithmic contact weight are integrable. -/
public theorem gauss_contactLog_pow_integrable {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun z => gaussContactLog z ^ k) := by
  let ε : ℝ := ((k : ℝ) + 1)⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hα : (k : ℝ) * ε < (Module.finrank ℝ Plane : ℝ) := by
    rw [hdim]
    dsimp only [ε]
    rw [← div_eq_mul_inv]
    linarith only [div_lt_one (show 0 < (k : ℝ) + 1 by positivity) |>.mpr
      (show (k : ℝ) < k + 1 by linarith)]
  suffices hi : IntegrableOn (fun z => gaussContactLog z ^ k) (ball (0 : Plane) (3 / 4)) by
    rw [← integrable_indicator_iff measurableSet_ball] at hi
    refine hi.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ ball (0 : Plane) (3 / 4)
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      simp only [gaussContactLog, indicator_of_notMem hz, zero_pow hk]
  refine integrableOn_ball_of_norm_le_rpow (by omega : 1 ≤ Module.finrank ℝ Plane)
    (C := (1 + ε⁻¹) ^ k) hα ?_ (gauss_contactLog_measurable.pow_const k).aestronglyMeasurable
  have hn : ∀ᵐ z : Plane ∂volume, z ≠ 0 := Measure.ae_ne _ _
  filter_upwards [ae_restrict_of_ae hn, ae_restrict_mem (μ := (volume : Measure Plane))
    measurableSet_ball] with z hz₀ hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
  have hzle : ‖z‖ ≤ 1 := by
    have H : ‖z‖ < 3 / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    linarith
  have hlog := Real.log_le_rpow_div (one_div_nonneg.mpr (norm_nonneg z)) hε
  rw [one_div, Real.inv_rpow (norm_nonneg z), ← Real.rpow_neg (norm_nonneg z)] at hlog
  have hpow : 1 ≤ ‖z‖ ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hzpos hzle (neg_nonpos.mpr hε.le)
  have he : 1 + Real.log (1 / ‖z‖) ≤ (1 + ε⁻¹) * ‖z‖ ^ (-ε) := by
    rw [one_div]
    rw [div_eq_mul_inv] at hlog
    linarith only [hpow, hlog]
  rw [Real.norm_of_nonneg (pow_nonneg (gauss_contactLog_nonneg z) _)]
  rw [gaussContactLog, indicator_of_mem hz]
  have hh := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log (1 / ‖z‖) from
    add_nonneg zero_le_one (Real.log_nonneg ((le_div_iff₀ hzpos).mpr (by linarith)))) he k
  refine hh.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ (-ε)) k,
    ← Real.rpow_mul (norm_nonneg z)]
  congr 2
  ring

/-- The reciprocal contact distance belongs to the power (3/2) used in Step 1. -/
public theorem gauss_contactInv_rpow_integrable :
    Integrable (fun z => gaussContactInv z ^ (3 / 2 : ℝ)) := by
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  suffices hi : IntegrableOn (fun z => gaussContactInv z ^ (3 / 2 : ℝ))
      (ball (0 : Plane) (3 / 4)) by
    rw [← integrable_indicator_iff measurableSet_ball] at hi
    refine hi.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ ball (0 : Plane) (3 / 4)
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      simp only [gaussContactInv, indicator_of_notMem hz, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hm : Measurable (fun z => gaussContactInv z ^ (3 / 2 : ℝ)) := by
    have H := gauss_contactInv_measurable
    fun_prop
  refine integrableOn_ball_of_norm_le_rpow (by omega : 1 ≤ Module.finrank ℝ Plane)
    (C := 1) (α := 3 / 2) (by rw [hdim]; norm_num)
    ?_ hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) measurableSet_ball] with z hz
  rw [gaussContactInv, indicator_of_mem hz, Real.norm_of_nonneg (by positivity),
    Real.inv_rpow (norm_nonneg z), Real.rpow_neg (norm_nonneg z), one_mul]

end KPZ
