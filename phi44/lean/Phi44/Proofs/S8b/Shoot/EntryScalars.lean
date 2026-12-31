module

public import Phi44.Defs.S8b.Flow
import Mathlib.Tactic.Linarith

/-! Scalar estimates for the initial coordinates and the bare mass band
in the proof of Lemma 8.14, particularly line 2297. -/

namespace Phi44.Proofs

open Set

/-- The buffered entry band lies in the bare-mass range. -/
public theorem shooting_entry_band_inside {t d : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 4) (hd : d ≤ 1 / 4) :
    Icc (bandCentre t - d) (bandCentre t + d) ⊆ Ioo (-1 : ℝ) 1 := by
  have hp : 0 < 1 - t / 64 := by linarith only [ht₁]
  have h₀ : 0 ≤ bandCentre t := div_nonneg ht hp.le
  have h₁ : bandCentre t ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith only [ht₁])
  exact fun l hl => ⟨by linarith only [hl.1, hd, h₀], by linarith only [hl.2, hd, h₁]⟩

/-- The zeroth-order mass correction vanishes at the band center and
varies on the initial band by at most twice its radius. -/
public theorem shooting_entry_gaussian_mass {mass t : ℝ} (hmass : -1 ≤ mass)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 4) :
    |(1 + mass / 64)⁻¹ * mass - t| ≤ 2 * |mass - bandCentre t| := by
  let θ := (1 + mass / 64)⁻¹
  have hd : 0 < 1 + mass / 64 := by linarith only [hmass]
  have hp : 0 < 1 - t / 64 := by linarith only [ht₁]
  have htθ : 0 < θ := inv_pos.mpr hd
  have hθ : θ ≤ 2 := (inv_le_iff_one_le_mul₀ hd).mpr (by linarith only [hmass])
  have he : θ * mass - t = θ * (1 - t / 64) * (mass - bandCentre t) := by
    unfold bandCentre θ
    field_simp [hd.ne', hp.ne', (show 64 + mass ≠ 0 by linarith only [hmass]), (show 64 - t ≠ 0 by linarith only [ht₁])]
    ring
  change |θ * mass - t| ≤ _
  rw [he, abs_mul, abs_of_nonneg (mul_nonneg htθ.le hp.le)]
  calc
    _ ≤ (2 * 1) * |mass - bandCentre t| :=
      mul_le_mul_of_nonneg_right (mul_le_mul hθ (by linarith only [ht]) hp.le (by norm_num)) (abs_nonneg _)
    _ = _ := by ring

/-- The entry derivative and quartic coupling are strictly positive
and uniformly close to their free normalizations. -/
public theorem shooting_entry_positive {mass g D G z : ℝ} (hm : mass ∈ Icc (-1 : ℝ) 1)
    (hg : 0 < g) (hDg : D * g ≤ 1 / 100)
    (hG : |6 * G - 6 * g * ((1 + mass / 64)⁻¹) ^ 4| ≤ D * g ^ 2)
    (hz : |z - ((1 + mass / 64)⁻¹) ^ 2| ≤ D * g) :
    |G / g - 1| ≤ 1 / 10 ∧ 1 / 2 ≤ z ∧ z ≤ 2 := by
  let θ := (1 + mass / 64)⁻¹
  have hd : 0 < 1 + mass / 64 := by linarith only [hm.1]
  have hθ₁ : (64 / 65 : ℝ) ≤ θ := by
    have hh := inv_anti₀ hd (show 1 + mass / 64 ≤ 65 / 64 by linarith only [hm.2])
    norm_num at hh
    exact hh
  have hθ₂ : θ ≤ (64 / 63 : ℝ) := by
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 63 / 64)
      (show 63 / 64 ≤ 1 + mass / 64 by linarith only [hm.1])
    norm_num at hh
    exact hh
  have hθ₀ : 0 ≤ θ := (inv_pos.mpr hd).le
  have hθ₂lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64 / 65) hθ₁ 2
  have hθ₂hi := pow_le_pow_left₀ hθ₀ hθ₂ 2
  have hθ₄lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64 / 65) hθ₁ 4
  have hθ₄hi := pow_le_pow_left₀ hθ₀ hθ₂ 4
  have hh := mul_le_mul_of_nonneg_right hDg hg.le
  change |6 * G - 6 * g * θ ^ 4| ≤ D * g ^ 2 at hG
  change |z - θ ^ 2| ≤ D * g at hz
  have hlo : (9 / 10 : ℝ) * g ≤ G := by
    have h := mul_le_mul_of_nonneg_left hθ₄lo hg.le
    norm_num at h
    nlinarith only [h, (abs_le.mp hG).1, hh, hg]
  have hhi : G ≤ (11 / 10 : ℝ) * g := by
    have h := mul_le_mul_of_nonneg_left hθ₄hi hg.le
    norm_num at h
    nlinarith only [h, (abs_le.mp hG).2, hh, hg]
  have hzlo : (1 / 2 : ℝ) ≤ z := by
    norm_num at hθ₂lo
    nlinarith only [hθ₂lo, (abs_le.mp hz).1, hDg]
  have hzhi : z ≤ 2 := by
    norm_num at hθ₂hi
    nlinarith only [hθ₂hi, (abs_le.mp hz).2, hDg]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, hzlo, hzhi⟩
  · have hh := (le_div_iff₀ hg).mpr hlo
    linarith only [hh]
  · have hh := (div_le_iff₀ hg).mpr hhi
    linarith only [hh]

end Phi44.Proofs
