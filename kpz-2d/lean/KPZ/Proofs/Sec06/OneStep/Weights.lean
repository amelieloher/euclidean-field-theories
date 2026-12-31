module

public import KPZ.Proofs.Sec06.OneStep.WeightedInsertion
public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec06.OneStep.Schedule

/-! Comparison of the normalized position weight and the two schedule weights. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.OneStep

private theorem next_min_le {l : ℝ≥0∞} (T : ℝ) (i : ℕ) :
    min (smoothingSchedule l T (i+1)) (l.toReal^2) ≤ 2 * min (smoothingSchedule l T i) (l.toReal^2) := by
  let s := smoothingSchedule l T i
  let L := l.toReal^2
  rw [smoothingSchedule]
  change min (s + min s L) L ≤ 2*min s L
  rcases le_total s L with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans_eq (by ring)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by dsimp [L]; nlinarith only [sq_nonneg l.toReal])

public theorem scheduleWeight_data {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (T : ℝ) (i n : ℕ) :
    Measurable (scheduleWeight l T i (n := n)) ∧
    IsPeriodicTest l (scheduleWeight l T i (n := n)) ∧
    (∀ X : Fin n → Plane, 0 ≤ scheduleWeight l T i X) ∧
    ∃ B, ∀ X : Fin n → Plane, scheduleWeight l T i X ≤ B := by
  let c := (Real.sqrt (min (smoothingSchedule l T i) (l.toReal^2)))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he (X : Fin n → Plane) : scheduleWeight l T i X = 1 + c * ∑ j, torusNorm l (X j) := rfl
  have hm (j : Fin n) : Measurable (fun X : Fin n → Plane => torusNorm l (X j)) :=
    (Metric.continuous_infDist_pt (s := lattice l)).measurable.comp (measurable_pi_apply j)
  refine ⟨?_, ?_, fun X => add_nonneg zero_le_one (mul_nonneg hc
    (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg)), ⟨1+c*(n*l.toReal), ?_⟩⟩
  · change Measurable (fun X : Fin n → Plane => 1 + c * ∑ j, torusNorm l (X j))
    exact ((Finset.measurable_sum _ fun j _ => hm j).const_mul c).const_add 1
  · intro β hβ X
    simp only [he, Pi.add_apply, torusNorm_periodic l (hβ _)]
  · intro X
    rw [he]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      _ ≤ ∑ _j : Fin n, l.toReal := Finset.sum_le_sum fun j _ =>
        torusNorm_le_side (zero_lt_one.trans_le hl) hlt (X j)
      _ = _ := by simp

public theorem scheduleWeight_rescale (l : ℝ≥0∞) (T : ℝ) (i : ℕ)
    (a : ℝ) (ha : 0 < a) (he : a = Real.sqrt (min (smoothingSchedule l T i) (l.toReal^2)))
    {n : ℕ} (X : Fin n → Plane) :
    scheduleWeight l T i (fun j => a • X j) = positionWeight (l / ENNReal.ofReal a) X := by
  simp only [scheduleWeight, ← he, torusNorm_rescale l ha, ← Finset.mul_sum,
    ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, positionWeight]

public theorem scheduleWeight_next_compare (l : ℝ≥0∞) (T : ℝ) (i : ℕ)
    {a : ℝ} (ha : 0 < a) (he : a = Real.sqrt (min (smoothingSchedule l T i) (l.toReal^2)))
    {n : ℕ} (X : Fin n → Plane) :
    positionWeight (l / ENNReal.ofReal a) (fun j => a⁻¹ • X j) ≤ 2 * scheduleWeight l T (i+1) X := by
  have h := scheduleWeight_rescale l T i a ha he (fun j => a⁻¹ • X j)
  simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] at h
  rw [← h]
  let m := min (smoothingSchedule l T i) (l.toReal^2)
  let m' := min (smoothingSchedule l T (i+1)) (l.toReal^2)
  have hm : 0 < m := Real.sqrt_pos.mp (he ▸ ha)
  have hm' : 0 < m' := lt_of_lt_of_le hm (min_le_min (by
    rw [smoothingSchedule]
    exact le_add_of_nonneg_right hm.le) le_rfl)
  have hle : Real.sqrt m' ≤ 2 * a := by
    calc
      _ ≤ Real.sqrt (2 * m) := Real.sqrt_le_sqrt (next_min_le (l := l) T i)
      _ ≤ Real.sqrt (4 * m) := Real.sqrt_le_sqrt (by linarith only [hm.le])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num), ← he]
  have hc : a⁻¹ ≤ 2 * (Real.sqrt m')⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hm'), ← div_eq_inv_mul, div_le_iff₀ ha]
    exact hle
  rw [scheduleWeight, scheduleWeight, ← he]
  change 1 + a⁻¹ * (∑ j, torusNorm l (X j)) ≤ 2 * (1 + (Real.sqrt m')⁻¹ * ∑ j, torusNorm l (X j))
  have hh := mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg
    (s := Finset.univ) (f := fun j => torusNorm l (X j)) fun _ _ => Metric.infDist_nonneg)
  linarith only [hh]

end KPZ.OneStep
