module

public import SigmaModel.Statements.Cluster.Profile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Values and integrability of the annular profile

Auxiliary facts for `ScreenProfile` and `ScreenProfileSupport`, L5856–L5858 and L5862–L5867.

-/

public section

open MeasureTheory

namespace SigmaModel.ScreenProfile

theorem inner_le_outer {u v : ℝ} (hu : 0 < u) (hv : Real.exp 1 * u ≤ v) : u ≤ v := by
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

/-- Elementary properties of the annular integral. -/
theorem values (χ : Amb 2 → ℝ) (h : IsScreenCutoff χ) {u v : ℝ} (hu : 0 < u)
    (hv : Real.exp 1 * u ≤ v) :
    (∀ z : Amb 2, IntervalIntegrable (fun t : ℝ => χ (t⁻¹ • z) / t) volume u v) ∧
    1 ≤ screenProfileLog u v ∧ (∀ z, screenProfile χ u v (-z) = screenProfile χ u v z) ∧
      (∀ z, ‖z‖ ≤ u → screenProfile χ u v z = 1) ∧
      (∀ z, 2 * v ≤ ‖z‖ → screenProfile χ u v z = 0) := by
  have huv : u ≤ v := inner_le_outer hu hv
  have hv0 : 0 < v := hu.trans_le huv
  have hlog : 1 ≤ screenProfileLog u v := by
    unfold screenProfileLog
    rw [Real.le_log_iff_exp_le (div_pos hv0 hu), le_div_iff₀ hu]; exact hv
  refine ⟨fun z => ?_, hlog, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : t ≠ 0 := (hu.trans_le ht.1).ne'
    have hc := h.1.continuous
    exact ((hc.continuousAt.comp ((continuousAt_inv₀ ht0).smul continuousAt_const)).div
      continuousAt_id ht0).continuousWithinAt
  · unfold screenProfile
    congr 2; funext t; rw [h.2.1 (t⁻¹ • -z) (t⁻¹ • z) (by simp [norm_smul])]
  · unfold screenProfile
    have : ∫ t in u..v, χ (t⁻¹ • z) / t = ∫ t in u..v, t⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le huv] at ht
      have ht0 : 0 < t := hu.trans_le ht.1
      have : ‖t⁻¹ • z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), inv_mul_le_iff₀ ht0]
        linarith [ht.1]
      simp only [h.2.2.1 _ this, one_div]
    rw [this, integral_inv_of_pos hu hv0]
    have h0 : screenProfileLog u v ≠ 0 := by intro h0; rw [h0] at hlog; norm_num at hlog
    exact inv_mul_cancel₀ h0
  · unfold screenProfile
    have : ∫ t in u..v, χ (t⁻¹ • z) / t = ∫ t in u..v, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le huv] at ht
      have ht0 : 0 < t := hu.trans_le ht.1
      have : 2 ≤ ‖t⁻¹ • z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), ← div_eq_inv_mul,
          le_div_iff₀ ht0]
        linarith [ht.2]
      simp only [h.2.2.2 _ this, zero_div]
    rw [this]; simp

/-- A bound independent of the two radii. -/
theorem bounded (χ : Amb 2 → ℝ) (h : IsScreenCutoff χ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u v : ℝ, 0 < u → Real.exp 1 * u ≤ v → ∀ z, |screenProfile χ u v z| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Amb 2) 2).exists_bound_of_continuousOn
    h.1.continuous.continuousOn
  have hb : ∀ x, |χ x| ≤ |M| + 1 := fun x => by
    rcases le_total ‖x‖ 2 with hx | hx
    · have := hM x (by simpa using hx)
      rw [Real.norm_eq_abs] at this; linarith [le_abs_self M]
    · rw [h.2.2.2 x hx, abs_zero]; positivity
  refine ⟨|M| + 1, by positivity, fun u v hu hv z => ?_⟩
  have huv : u ≤ v := inner_le_outer hu hv
  have hv0 : 0 < v := hu.trans_le huv
  have hl := (values χ h hu hv).2.1
  have hl0 : 0 < screenProfileLog u v := by linarith
  have hnn : 0 ≤ (screenProfileLog u v)⁻¹ := (inv_pos.mpr hl0).le
  have hi : |∫ t in u..v, χ (t⁻¹ • z) / t| ≤ (|M| + 1) * screenProfileLog u v := by
    have h2 : IntervalIntegrable (fun t : ℝ => (|M| + 1) * t⁻¹) volume u v :=
      (intervalIntegral.intervalIntegrable_inv (fun t ht => by
        rw [Set.uIcc_of_le huv] at ht; exact (hu.trans_le ht.1).ne') continuousOn_id).const_mul _
    have := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => χ (t⁻¹ • z) / t) huv
      (Filter.Eventually.of_forall fun t ht => by
        have ht0 : 0 < t := hu.trans ht.1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hb _) (inv_pos.mpr ht0).le) h2
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hu hv0] at this
    exact this
  unfold screenProfile
  rw [abs_mul, abs_of_nonneg hnn]
  calc _ ≤ (screenProfileLog u v)⁻¹ * ((|M| + 1) * screenProfileLog u v) :=
        mul_le_mul_of_nonneg_left hi hnn
    _ = |M| + 1 := by field_simp

end SigmaModel.ScreenProfile
