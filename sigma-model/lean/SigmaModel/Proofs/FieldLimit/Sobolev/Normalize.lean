module

public import SigmaModel.Proofs.FieldLimit.Sobolev.Tests

/-! One cutoff normalization for all cell generations (L8280–L8282). -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace SigmaModel.FieldSobolev

open Bg Bg.DyadicNegativeSobolev FieldPaths

private theorem cutoff_derivative_bound {χ : E2 → ℝ} (hc : HasCompactSupport χ)
    (hχ : ContDiff ℝ 1 χ) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, |χ x| ≤ b ∧ ‖fderiv ℝ χ x‖ ≤ b := by
  obtain ⟨b₁, hb₁⟩ := hc.isCompact.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hdc := hc.fderiv (𝕜 := ℝ)
  obtain ⟨b₂, hb₂⟩ := hdc.isCompact.exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by norm_num)).continuousOn
  let b := 1 + |b₁| + |b₂|
  refine ⟨b, by positivity, fun x => ⟨?_, ?_⟩⟩
  · by_cases hx : χ x = 0
    · rw [hx, abs_zero]; positivity
    · have h := hb₁ x (subset_closure hx)
      rw [Real.norm_eq_abs] at h
      exact h.trans (by dsimp [b]; linarith [le_abs_self b₁, abs_nonneg b₂])
  · by_cases hx : fderiv ℝ χ x = 0
    · rw [hx, norm_zero]; positivity
    · exact (hb₂ x (subset_closure hx)).trans
        (by dsimp [b]; linarith [le_abs_self b₂, abs_nonneg b₁])

/-- A single positive scalar normalizes all localized cell tests in the corrected statement. -/
theorem normalize_cell_tests {a : E2} {L A : ℝ} (hL : 0 < L) {χ : E2 → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hs : ∀ x, A < ‖x‖ → χ x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ l (i : CellIndex l), ∃ V,
      IsFieldBV (cellTest a L (c⁻¹ • χ) l i) A V ∧
      eLpNorm (cellTest a L (c⁻¹ • χ) l i) 1 volume ≤ 1 ∧
      fieldBVSize (cellTest a L (c⁻¹ • χ) l i) V ≤ ENNReal.ofReal ((2 : ℝ) ^ l) := by
  obtain ⟨D, hD, H⟩ := cell_bv (a := a) (A := A) hL
  obtain ⟨b, hb, hbχ⟩ := cutoff_derivative_bound hc hχ
  let c := b * D
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hc' : 0 < c := by positivity
  refine ⟨c, hc', fun l i => ?_⟩
  have hbound (x : E2) :
      |(c⁻¹ • χ) x| ≤ D⁻¹ ∧ ‖fderiv ℝ (c⁻¹ • χ) x‖ ≤ D⁻¹ := by
    have he : c⁻¹ * b = D⁻¹ := by dsimp [c]; field_simp
    constructor
    · change |c⁻¹ * χ x| ≤ D⁻¹
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc'.le), ← he]
      exact mul_le_mul_of_nonneg_left (hbχ x).1 (by positivity)
    · rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc'.le), ← he]
      exact mul_le_mul_of_nonneg_left (hbχ x).2 (by positivity)
  obtain ⟨V, hV, hsize⟩ := H (c⁻¹ • χ) D⁻¹ (by positivity)
    (show ContDiff ℝ 1 (c⁻¹ • χ) from hχ.const_smul (c⁻¹))
    hbound (fun x hx => by simp [hs x hx]) l i
  have hnorm := (cell_test_norms (a := a) hL (inv_nonneg.mpr hD'.le)
    (show Continuous (c⁻¹ • χ) from hχ.continuous.const_smul c⁻¹)
    (fun x => (hbound x).1) l i).1
  refine ⟨V, hV, hnorm.trans ?_, hsize.trans_eq ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hD)
  · rw [inv_mul_cancel₀ hD'.ne', one_mul]

end SigmaModel.FieldSobolev
