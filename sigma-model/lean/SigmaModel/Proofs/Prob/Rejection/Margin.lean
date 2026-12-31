module

public import SigmaModel.Statements.Prob.Sampling
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# ProbRejectionMargin
P2:L5674–5677. Integrate the inverse power on the two sides of the threshold.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace SigmaModel

private theorem margin_real_integral (s t : ℝ) (hs : s < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IntervalIntegrable (fun x : ℝ => |x - t| ^ (-s)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, |x - t| ^ (-s)) =
        (t ^ (1-s) + (1-t) ^ (1-s)) / (1-s) := by
  have hp : -1 < -s := by linarith
  have hleft : IntervalIntegrable (fun x : ℝ => (t - x) ^ (-s)) volume 0 t := by
    have h := (intervalIntegrable_rpow' (a := 0) (b := t) hp).comp_sub_left t
    simpa using h.symm
  have hright : IntervalIntegrable (fun x : ℝ => (x - t) ^ (-s)) volume t 1 := by
    have h := (intervalIntegrable_rpow' (a := 0) (b := 1-t) hp).comp_sub_right t
    simpa using h
  have heleft : EqOn (fun x : ℝ => (t - x) ^ (-s))
      (fun x : ℝ => |x - t| ^ (-s)) (uIcc 0 t) := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    change (t - x) ^ (-s) = |x - t| ^ (-s)
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  have heright : EqOn (fun x : ℝ => (x - t) ^ (-s))
      (fun x : ℝ => |x - t| ^ (-s)) (uIcc t 1) := by
    intro x hx
    rw [uIcc_of_le ht'] at hx
    change (x - t) ^ (-s) = |x - t| ^ (-s)
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hl := hleft.congr (fun x hx => heleft (uIoc_subset_uIcc hx))
  have hr := hright.congr (fun x hx => heright (uIoc_subset_uIcc hx))
  refine ⟨hl.trans hr, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
    ← intervalIntegral.integral_congr heleft, ← intervalIntegral.integral_congr heright]
  rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ (-s)),
    intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x ^ (-s))]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl hp), integral_rpow (Or.inl hp)]
  have hzero : (0 : ℝ) ^ (-s + 1) = 0 := Real.zero_rpow (by linarith)
  simp only [hzero, sub_zero]
  rw [show -s + 1 = 1-s by ring, ← add_div]

theorem ProbRejectionMargin.proof : ProbRejectionMargin.Stmt := by
  intro s hs hs' t ht ht'
  have hm : Measurable (fun x : ℝ => (ENNReal.ofReal |x-t|) ^ (-s)) :=
    ENNReal.continuous_rpow_const.measurable.comp
      ((continuous_abs.measurable.comp (measurable_id.sub_const t)).ennreal_ofReal)
  rw [← lintegral_map hm measurable_subtype_coe, unitInterval.measurePreserving_coe.map_eq]
  have he : (fun x : ℝ => (ENNReal.ofReal |x-t|) ^ (-s)) =ᵐ[
      (volume : Measure ℝ).restrict (Icc 0 1)]
      fun x => ENNReal.ofReal (|x-t| ^ (-s)) := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae hne] with x hx
    exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (sub_ne_zero.mpr hx))
  rw [lintegral_congr_ae he]
  obtain ⟨hi, hv⟩ := margin_real_integral s t hs' ht ht'
  have hI : IntegrableOn (fun x : ℝ => |x-t| ^ (-s)) (Icc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _)]
  have hJ : (volume : Measure ℝ).restrict (Icc 0 1) =
      volume.restrict (Ioc 0 1) := Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hJ, ← intervalIntegral.integral_of_le zero_le_one, hv]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by linarith)
  have ha := Real.rpow_le_one ht ht' (show 0 ≤ 1-s by linarith)
  have hb := Real.rpow_le_one (show 0 ≤ 1-t by linarith) (show 1-t ≤ 1 by linarith)
    (show 0 ≤ 1-s by linarith)
  linarith

end SigmaModel
