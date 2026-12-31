module

import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Sec11.Units.Scale
public import KPZ.Statements.Sec11.PrelimitKernel
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sanity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Comparisons of the scales at a fixed positive duration

Use the planar growth bounds in the same two-sided window.
The duration is fixed before the limit in the index.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

variable {η : Mollifier} {Cw : ℝ}

/-- The duration bound for the eventual kernel formula. -/
public theorem time_mul_tendsto {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {r : ℝ} (hr : 0 < r) : Tendsto (fun n => (S n).T * r) atTop atTop :=
  (tendsto_id.atTop_mul_const hr).comp hS.1

/-- The area and fluctuation scales tend to infinity. -/
public theorem size_tendsto {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G) :
    Tendsto (fun n => (S n).size η (S n).T) atTop atTop := by
  have ht := hS.1.atTop_div_const (show 0 < (2 : ℝ) by norm_num)
  have hGp := inv_pos.mpr (zero_lt_one.trans_le hG.2.2.2.1)
  have hb := ((tendsto_rpow_atTop hG.1).comp ht).const_mul_atTop hGp
  apply tendsto_atTop_mono' _ ?_ hb
  filter_upwards [hS.1.eventually_ge_atTop (2 : ℝ)] with n hn
  have h := (hG.2.2.2.2 (S n).Ωp (S n).Pp (S n).ξp (S n).whiteP
    (S n).d (S n).v (S n).window 2 (S n).T le_rfl hn).1
  exact h.trans (div_le_self (Units.size_pos (S n) _).le (Units.size_one_le (S n) 2))

/-- The size at a fixed multiple of the reference duration is bounded by a fixed
multiple of the reference size. -/
public theorem eventually_size_mul_le {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B > 0, ∀ᶠ n in atTop, (S n).size η ((S n).T * τ) ≤ B * (S n).size η (S n).T := by
  have hGp := zero_lt_one.trans_le hG.2.2.2.1
  by_cases h : 1 ≤ τ
  · refine ⟨G * τ ^ c, mul_pos hGp (Real.rpow_pos_of_pos hτ _), ?_⟩
    filter_upwards [hS.1.eventually_ge_atTop (2 : ℝ)] with n hn
    let T := (S n).T
    have hT : 0 < T := by dsimp [T]; linarith
    have hcomp := (hG.2.2.2.2 (S n).Ωp (S n).Pp (S n).ξp (S n).whiteP
      (S n).d (S n).v (S n).window T (T * τ) hn (le_mul_of_one_le_right hT.le h)).2
    rw [show T * τ / T = τ by field_simp] at hcomp
    exact (div_le_iff₀ (Units.size_pos (S n) T)).1 hcomp
  · refine ⟨G, hGp, ?_⟩
    filter_upwards [hS.1.eventually_ge_atTop (2 : ℝ),
      (time_mul_tendsto hS hτ).eventually_ge_atTop (2 : ℝ)] with n hn hn'
    let T := (S n).T
    have hT : 0 < T := by dsimp [T]; linarith
    have hle : T * τ ≤ T := mul_le_of_le_one_right hT.le (le_of_not_ge h)
    have hcomp := (hG.2.2.2.2 (S n).Ωp (S n).Pp (S n).ξp (S n).whiteP
      (S n).d (S n).v (S n).window (T * τ) T hn' hle).1
    have hr : 1 ≤ T / (T * τ) :=
      (le_div_iff₀ (mul_pos hT hτ)).2 (by simpa only [one_mul] using hle)
    have hratio : G⁻¹ ≤ (S n).size η T / (S n).size η (T * τ) :=
      (le_mul_of_one_le_right (inv_nonneg.mpr hGp.le) (Real.one_le_rpow hr hG.1.le)).trans hcomp
    have hd := (le_div_iff₀ (Units.size_pos (S n) (T * τ))).1 hratio
    exact (le_div_iff₀ (inv_pos.mpr hGp)).2 (by simpa only [mul_comm] using hd) |>.trans_eq
      (by rw [div_inv_eq_mul, mul_comm])

/-- In a jointly scaling sequence the box-size threshold at each fixed rescaled
duration eventually holds for every fixed multiple of its radius. -/
public theorem eventually_box_threshold {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G) {τ : ℝ} (hτ : 0 < τ)
    (K : ℝ) :
    ∀ᶠ n in atTop, K * growthRadius η (S n).d (S n).v (S n).Pp (S n).ξp ((S n).T * τ)
      ≤ (S n).side.toReal := by
  obtain ⟨B, hB, hBnd⟩ := eventually_size_mul_le hS hG hτ
  filter_upwards [hBnd, hS.1.eventually_ge_atTop (2 : ℝ),
    hS.2.eventually_ge_atTop (max 0 K * Real.sqrt (τ * B))] with n hn ht hside
  let A := (S n).size η (S n).T
  let r := (S n).radius η
  let r' := growthRadius η (S n).d (S n).v (S n).Pp (S n).ξp ((S n).T * τ)
  have ht' : 0 < (S n).T := by linarith
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos ht' (Units.size_pos (S n) _))
  have hr' : 0 ≤ r' := Real.sqrt_nonneg _
  have hroot : r' ≤ Real.sqrt (τ * B) * r := by
    calc
      r' ≤ Real.sqrt (((S n).T * τ) * (B * A)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hn (mul_nonneg ht'.le hτ.le))
      _ = Real.sqrt ((τ * B) * ((S n).T * A)) := by congr 1; ring
      _ = _ := Real.sqrt_mul (mul_nonneg hτ.le hB.le) _
  exact ((mul_le_mul_of_nonneg_right (le_max_right 0 K) hr').trans
    (mul_le_mul_of_nonneg_left hroot (le_max_left 0 K))).trans
      (by rw [← mul_assoc]; exact (le_div_iff₀ hr).1 hside)

/-- The box coordinates at the shorter or longer duration have comparable radii. -/
public theorem eventually_radius_le_mul_duration_radius {S : ℕ → KernelScale Cw}
    (hS : IsJointScaling η S) {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ B > 0, ∀ᶠ n in atTop, (S n).radius η ≤
      B * growthRadius η (S n).d (S n).v (S n).Pp (S n).ξp ((S n).T * τ) := by
  let S' (i : ℕ) : KernelScale Cw := { S i with T := (S i).T * τ }
  have hS' : IsJointScaling η S' := by
    refine ⟨time_mul_tendsto hS hτ, tendsto_atTop.2 fun K => ?_⟩
    filter_upwards [eventually_box_threshold hS hG hτ K,
      (time_mul_tendsto hS hτ).eventually_gt_atTop 0] with n hn ht
    have hr : 0 < (S' n).radius η := Real.sqrt_pos.mpr (mul_pos ht (Units.size_pos (S' n) _))
    exact (le_div_iff₀ hr).2 hn
  obtain ⟨B, hB, hsize⟩ := eventually_size_mul_le hS' hG (inv_pos.mpr hτ)
  have he (n : ℕ) : (S' n).T * τ⁻¹ = (S n).T := by
    change (S n).T * τ * τ⁻¹ = _
    rw [mul_assoc, mul_inv_cancel₀ hτ.ne', mul_one]
  refine ⟨Real.sqrt (B / τ), Real.sqrt_pos.mpr (div_pos hB hτ), ?_⟩
  filter_upwards [hsize, (time_mul_tendsto hS hτ).eventually_gt_atTop 0] with n hn ht
  rw [he n] at hn
  have ht' : 0 < (S n).T := pos_of_mul_pos_left ht hτ.le
  let A := (S n).size η ((S n).T * τ)
  calc
    (S n).radius η ≤ Real.sqrt ((S n).T * (B * A)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hn ht'.le)
    _ = Real.sqrt ((B / τ) * (((S n).T * τ) * A)) := by congr 1; field_simp
    _ = _ := Real.sqrt_mul (div_nonneg hB.le hτ.le) _

/-- The logarithmic prefactors in the heat and Laplace estimates are negligible
on the fluctuation scale. -/
public theorem eventually_log_time_small {S : ℕ → KernelScale Cw}
    (hS : IsJointScaling η S) {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |Real.log (a * (S n).T)| ≤ ε * (S n).size η (S n).T := by
  let b := ε * G⁻¹ / (2 * a) ^ δ
  have hb : 0 < b := by
    have hGp := zero_lt_one.trans_le hG.2.2.2.1
    dsimp [b]
    positivity
  have hlog := ((isLittleO_log_rpow_atTop hG.1).const_mul_right hb.ne').eventuallyLE
  filter_upwards [hS.1.eventually_ge_atTop (2 : ℝ), (hS.1.const_mul_atTop ha).eventually hlog]
    with n hn hnlog
  let T := (S n).T
  have ht : 0 < T := by dsimp [T]; linarith
  have hL : b * (a * T) ^ δ = ε * (G⁻¹ * (T / 2) ^ δ) := by
    rw [show a * T = (2 * a) * (T / 2) by ring, Real.mul_rpow (by positivity) (by positivity)]
    dsimp [b]
    field_simp [(Real.rpow_pos_of_pos (show 0 < 2 * a by positivity) δ).ne']
  have hbound : |Real.log (a * T)| ≤ b * (a * T) ^ δ := by
    change ‖Real.log (a * T)‖ ≤ ‖b * (a * T) ^ δ‖ at hnlog
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ b * (a * T) ^ δ)] using hnlog
  have hsize := (hG.2.2.2.2 (S n).Ωp (S n).Pp (S n).ξp (S n).whiteP
    (S n).d (S n).v (S n).window 2 T le_rfl hn).1
  exact hbound.trans (hL.le.trans (mul_le_mul_of_nonneg_left
    (hsize.trans (div_le_self (Units.size_pos (S n) T).le (Units.size_one_le (S n) 2))) hε.le))

end KPZ.DerivativeProof
