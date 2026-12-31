module

public import KPZ.Proofs.Sec11.LimitHeights.Temporal
import KPZ.Proofs.Foundations.Flow.Pullback.Laws

/-! Comparing the Section 11 units for time increments and spatial oscillations. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw δ cStar G : ℝ} (B : StationaryScale η Cw)

/-- For (2 \le u \le T), the lower and upper growth comparisons in reversed units. -/
theorem size_ratio (hg : HasUniformGrowthBounds η Cw δ cStar G) {u : ℝ}
    (hu : 2 ≤ u) (hut : u ≤ B.T) :
    G⁻¹ * (u / B.T) ≤ B.size η u / B.size η B.T ∧
    B.size η u / B.size η B.T ≤ G * (u / B.T) ^ δ := by
  obtain ⟨hδ, hδc, hc, hG, h⟩ := hg
  have hu₀ : 0 < u := by linarith
  have hT : 0 < B.T := hu₀.trans_le hut
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have hq : 0 < u / B.T := div_pos hu₀ hT
  have hq₁ : u / B.T ≤ 1 := (div_le_one hT).mpr hut
  have h₁ := size_pos B u
  have h₂ := size_pos B B.T
  obtain ⟨hlo, hhi⟩ := h B.Ωp B.Pp B.ξp B.whiteP B.d B.v B.window u B.T hu hut
  change _ ≤ B.size η B.T / B.size η u at hlo
  change B.size η B.T / B.size η u ≤ _ at hhi
  have hflip : (B.T / u)⁻¹ = u / B.T := inv_div _ _
  constructor
  · have hh := (inv_le_inv₀ (mul_pos hG₀ (Real.rpow_pos_of_pos (div_pos hT hu₀) _))
        (div_pos h₂ h₁)).mpr hhi
    rw [mul_inv, ← Real.inv_rpow (div_nonneg hT.le hu₀.le), hflip, inv_div] at hh
    exact (mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hq hq₁ (show cStar ≤ 1 by linarith))
      (inv_nonneg.mpr hG₀.le)).trans hh
  · have hh := (inv_le_inv₀ (div_pos h₂ h₁) (mul_pos (inv_pos.mpr hG₀)
        (Real.rpow_pos_of_pos (div_pos hT hu₀) _))).mpr hlo
    rwa [mul_inv, inv_inv, ← Real.inv_rpow (div_nonneg hT.le hu₀.le), hflip, inv_div] at hh

theorem radius_ratio (hg : HasUniformGrowthBounds η Cw δ cStar G) {u : ℝ}
    (hu : 2 ≤ u) (hut : u ≤ B.T) :
    let r := growthRadius η B.d B.v B.Pp B.ξp u
    B.radius η * (u / B.T) ≤ Real.sqrt G * r ∧ r ≤ Real.sqrt G * B.radius η := by
  dsimp only
  let r := growthRadius η B.d B.v B.Pp B.ξp u
  let R := B.radius η
  have hu₀ : 0 < u := by linarith
  have hT : 0 < B.T := hu₀.trans_le hut
  have hG : 0 < G := zero_lt_one.trans_le hg.2.2.2.1
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hu₀ (size_pos B _))
  have hs : R ^ 2 = B.T * B.size η B.T :=
    Real.sq_sqrt (mul_nonneg hT.le (size_pos B _).le)
  have ht : r ^ 2 = u * B.size η u :=
    Real.sq_sqrt (mul_nonneg hu₀.le (size_pos B _).le)
  have hq : 0 ≤ u / B.T := div_nonneg hu₀.le hT.le
  obtain ⟨hlo, hhi⟩ := size_ratio B hg hu hut
  have hbelow : (u / B.T) * B.size η B.T ≤ G * B.size η u := by
    have hh := (le_div_iff₀ (size_pos B _)).mp hlo
    calc
      _ = G * (G⁻¹ * (u / B.T) * B.size η B.T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hG.le
  have habove : B.size η u ≤ G * B.size η B.T := by
    have hp : (u / B.T) ^ δ ≤ 1 :=
      Real.rpow_le_one hq ((div_le_one hT).mpr hut) hg.1.le
    exact (div_le_iff₀ (size_pos B _)).mp
      (hhi.trans (mul_le_of_le_one_right hG.le hp))
  have hR : 0 < R := radius_pos B hT
  change R * (u / B.T) ≤ Real.sqrt G * r ∧ r ≤ Real.sqrt G * R
  constructor
  · refine (sq_le_sq₀ (mul_nonneg hR.le hq) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, hs, Real.sq_sqrt hG.le, ht]
    calc
      _ = u * ((u / B.T) * B.size η B.T) := by field_simp
      _ ≤ u * (G * B.size η u) := mul_le_mul_of_nonneg_left hbelow hu₀.le
      _ = _ := by ring
  · refine (sq_le_sq₀ hr.le (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hG.le, ht, hs]
    calc
      _ ≤ B.T * (G * B.size η B.T) := mul_le_mul hut habove (size_pos B _).le hT.le
      _ = _ := by ring

/-- Convert the side-length condition to a constant threshold in the original units. -/
theorem smaller_side (hg : HasUniformGrowthBounds η Cw δ cStar G) {K u : ℝ}
    (hK : 0 ≤ K) (hu : 2 ≤ u) (hut : u ≤ B.T)
    (hside : K * Real.sqrt G ≤ B.side.toReal / B.radius η) :
    K * growthRadius η B.d B.v B.Pp B.ξp u ≤ B.side.toReal := by
  have hR := radius_pos B (show 0 < B.T by linarith)
  have hbound := (le_div_iff₀ hR).mp hside
  exact (mul_le_mul_of_nonneg_left (radius_ratio B hg hu hut).2 hK).trans
    (by simpa only [mul_assoc] using hbound)

end KPZ.LimitHeights
