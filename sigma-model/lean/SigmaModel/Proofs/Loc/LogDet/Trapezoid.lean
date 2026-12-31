module

public import SigmaModel.Proofs.Bg.Lattice.Poisson.Trapezoid
public import SigmaModel.Proofs.Loc.LogDet.Strip

/-! The endpoint correction for the transverse rate (L3143-L3145). -/

public section

open Real Set
open scoped Interval

namespace SigmaModel.LocLogDetStrip

theorem rate_sum_error {R : ℝ} (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ t w : ℕ, 0 < w → (t : ℝ) / w ≤ R →
      |(t : ℝ) * (∑ j ∈ Finset.range (w - 1), rate ((↑j + 1) / w)) -
        (t : ℝ) * w * (∫ x in (0 : ℝ)..1, rate x) + π * ((t : ℝ) / w) / 3| ≤
        A / (w : ℝ) ^ 2 := by
  obtain ⟨K, hK, htrap⟩ := Bg.Trapezoid.proof
  have hf : ContDiff ℝ 4 rate := rate_smooth
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv 4 (by norm_num)).continuousOn
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K * M * R, by positivity, ?_⟩
  intro t w hw hr
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
  have htR : 0 ≤ (t : ℝ) := by positivity
  have hd₀ : deriv rate 0 = 2 * π := by rw [(rate_hasDerivAt 0).deriv]; simp
  have hd₁ : deriv rate 1 = -2 * π := by rw [(rate_hasDerivAt 1).deriv]; simp
  have hcell := htrap rate hf M hM.le (fun x hx => by
    rw [← Real.norm_eq_abs]
    exact (hB x hx).trans (le_max_right _ _)) w hw
  rw [hd₀, hd₁, trapezoidal_integral] at hcell
  simp only [rate_zero, rate_one, zero_add, zero_div, sub_zero, mul_one] at hcell
  have he := mul_le_mul_of_nonneg_left hcell (mul_nonneg htR hwR.le)
  rw [← abs_of_nonneg (mul_nonneg htR hwR.le), ← abs_mul,
    abs_of_nonneg (mul_nonneg htR hwR.le)] at he
  convert he.trans ?_ using 1
  · congr 1
    field_simp
    ring
  · calc
      _ = (K * M * ((t : ℝ) / w)) / (w : ℝ) ^ 2 := by field_simp
      _ ≤ _ := by gcongr

end SigmaModel.LocLogDetStrip