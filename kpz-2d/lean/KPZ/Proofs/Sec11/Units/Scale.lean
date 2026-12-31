module

import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice
import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Additivity.Weight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-! Scale comparisons and spatial slices for Proposition 11.3. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Units

variable {η : Mollifier} {Cw δ cStar G : ℝ}

theorem size_one_le (B : KernelScale Cw) (t : ℝ) : 1 ≤ B.size η t :=
  one_le_twoEndedGrowthSize η B.v B.Pp B.d B.ξp t

theorem size_pos (B : KernelScale Cw) (t : ℝ) : 0 < B.size η t :=
  zero_lt_one.trans_le (size_one_le B t)

theorem time_mul_tendsto {B : ℕ → KernelScale Cw}
    (hB : IsJointScaling η B) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => r * (B n).T) atTop atTop :=
  (tendsto_id.const_mul_atTop hr).comp hB.1

theorem size_lower (hG : HasUniformGrowthBounds η Cw δ cStar G) (B : KernelScale Cw)
    {t : ℝ} (ht : 2 ≤ t) : G⁻¹ * (t / 2) ^ δ ≤ B.size η t := by
  have hh := (hG.2.2.2.2 B.Ωp B.Pp B.ξp B.whiteP B.d B.v B.window 2 t le_rfl ht).1
  change _ ≤ B.size η t / B.size η 2 at hh
  exact hh.trans (div_le_self (size_pos B t).le (size_one_le B 2))

theorem size_tendsto {B : ℕ → KernelScale Cw} (hB : IsJointScaling η B)
    (hG : HasUniformGrowthBounds η Cw δ cStar G) :
    Tendsto (fun n => (B n).size η (B n).T) atTop atTop := by
  have h := (tendsto_id.const_mul_atTop (inv_pos.mpr (zero_lt_one.trans_le hG.2.2.2.1))).comp
    ((tendsto_rpow_atTop hG.1).comp (hB.1.atTop_div_const (show 0 < (2 : ℝ) by norm_num)))
  exact tendsto_atTop_mono' _ ((hB.1.eventually_ge_atTop 2).mono fun n hn =>
    size_lower hG (B n) hn) h

theorem ratio_bounds {B : ℕ → KernelScale Cw} (hB : IsJointScaling η B)
    (hG : HasUniformGrowthBounds η Cw δ cStar G)
    {r r' : ℝ} (hr' : 0 < r') (hrr' : r' ≤ r) :
    ∀ᶠ n in atTop,
      G⁻¹ * (r / r') ^ δ ≤ (B n).size η (r * (B n).T) / (B n).size η (r' * (B n).T) ∧
      (B n).size η (r * (B n).T) / (B n).size η (r' * (B n).T) ≤ G * (r / r') ^ cStar := by
  filter_upwards [hB.1.eventually_ge_atTop 2, (time_mul_tendsto hB hr').eventually_ge_atTop 2]
    with n hn hn'
  have hh := hG.2.2.2.2 (B n).Ωp (B n).Pp (B n).ξp (B n).whiteP
    (B n).d (B n).v (B n).window _ _ hn' (mul_le_mul_of_nonneg_right hrr' (by linarith))
  rwa [mul_div_mul_right _ _ (by linarith : (B n).T ≠ 0)] at hh

theorem ratio_uniform {B : ℕ → KernelScale Cw} (hB : IsJointScaling η B)
    (hG : HasUniformGrowthBounds η Cw δ cStar G) {r : ℝ} (hr : 0 < r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop,
      a ≤ (B n).size η (r * (B n).T) / (B n).size η (B n).T ∧
      (B n).size η (r * (B n).T) / (B n).size η (B n).T ≤ b := by
  have hGp := zero_lt_one.trans_le hG.2.2.2.1
  by_cases h : 1 ≤ r
  · refine ⟨G⁻¹ * r ^ δ, G * r ^ cStar, by positivity, by positivity, ?_⟩
    simpa only [one_mul, div_one] using ratio_bounds hB hG zero_lt_one h
  · let a := G⁻¹ * (1 / r) ^ δ
    let b := G * (1 / r) ^ cStar
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    refine ⟨b⁻¹, a⁻¹, inv_pos.mpr hb, inv_pos.mpr ha, ?_⟩
    filter_upwards [ratio_bounds hB hG hr (le_of_not_ge h)] with n hn
    simp only [one_mul] at hn
    constructor
    · simpa only [inv_div] using inv_le_inv₀ hb (div_pos (size_pos (B n) _) (size_pos (B n) _))
        |>.mpr hn.2
    · simpa only [inv_div] using (inv_le_inv₀ (div_pos (size_pos (B n) _) (size_pos (B n) _)) ha).mpr hn.1

theorem radius_pos (B : KernelScale Cw) (hT : 0 < B.T) : 0 < B.radius η :=
  Real.sqrt_pos_of_pos (mul_pos hT (size_pos B _))

theorem radius_ratio (B : KernelScale Cw) {r : ℝ} (hr : 0 < r) (hT : 0 < B.T) :
    growthRadius η B.d B.v B.Pp B.ξp (r * B.T) / B.radius η =
      Real.sqrt (r * (B.size η (r * B.T) / B.size η B.T)) := by
  change Real.sqrt ((r * B.T) * B.size η (r * B.T)) / Real.sqrt (B.T * B.size η B.T) = _
  rw [← Real.sqrt_div (mul_nonneg (mul_nonneg hr.le hT.le) (size_pos B _).le)]
  congr 1
  rw [mul_assoc, mul_comm B.T, ← mul_assoc, mul_comm B.T (B.size η B.T), mul_div_mul_right _ _ hT.ne', mul_div_assoc]

theorem side_scaled_tendsto {B : ℕ → KernelScale Cw} (hB : IsJointScaling η B)
    (hG : HasUniformGrowthBounds η Cw δ cStar G) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (B n).side.toReal /
      growthRadius η (B n).d (B n).v (B n).Pp (B n).ξp (r * (B n).T)) atTop atTop := by
  obtain ⟨a, b, _, hb, hab⟩ := ratio_uniform hB hG hr
  have h := hB.2.atTop_div_const (Real.sqrt_pos_of_pos (mul_pos hr hb))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [hB.1.eventually_ge_atTop 2, hab] with n hn hratio
  let R := growthRadius η (B n).d (B n).v (B n).Pp (B n).ξp (r * (B n).T)
  have hn' : 0 < (B n).T := by linarith
  have hp := radius_pos (η := η) (B n) hn'
  have hR : 0 < R := Real.sqrt_pos_of_pos (mul_pos (mul_pos hr hn') (size_pos (B n) _))
  have hbound : R / (B n).radius η ≤ Real.sqrt (r * b) := by
    rw [radius_ratio (B n) hr hn']
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hratio.2 hr.le)
  change _ ≤ (B n).side.toReal / R
  rw [div_div]
  exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hR ((div_le_iff₀ hp).mp hbound |>.trans_eq
    (mul_comm _ _))

end KPZ.Units
