module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Comparison of the two square-root Fourier multipliers in paper line 3401. -/

public noncomputable section

namespace Phi44.Proofs.W2

/-- The reciprocal square roots of comparable symbols differ by the symbol
error divided by a quantity of order `r³`. -/
theorem inverseSqrtDifference {κ r d : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hd : (κ * r) ^ 2 ≤ d) :
    |(Real.sqrt d)⁻¹ - r⁻¹| ≤ |d - r ^ 2| / (κ * r ^ 3) := by
  have hd₀ : 0 ≤ d := (sq_nonneg _).trans hd
  have hroot := Real.le_sqrt_of_sq_le hd
  have hroot₀ : 0 < Real.sqrt d := (mul_pos hκ hr).trans_le hroot
  have hden : 0 < Real.sqrt d * r * (Real.sqrt d + r) := by positivity
  have hid : (Real.sqrt d)⁻¹ - r⁻¹ = (r ^ 2 - d) / (Real.sqrt d * r * (Real.sqrt d + r)) := by
    have he := Real.sq_sqrt hd₀
    field_simp
    linarith only [he]
  rw [hid, abs_div, abs_of_nonneg hden.le, abs_sub_comm]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  calc
    κ * r ^ 3 = κ * r * r * r := by ring
    _ ≤ Real.sqrt d * r * (Real.sqrt d + r) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hroot hr.le) (le_add_of_nonneg_left hroot₀.le)
        hr.le (mul_nonneg hroot₀.le hr.le)

/-- The periodic modulation in the common-noise comparison has the desired
pointwise `min{R⁻¹, r⁻¹}` majorant inside the scaled zone. Here `r` is the
frequency norm, `d` the scaled lattice symbol, and `θ` the cell phase. -/
theorem modulatedInverseSqrtDifference {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R r d θ : ℝ}, 0 < R → 0 < r → r ≤ K * R →
      (κ * r) ^ 2 ≤ d → |d - r ^ 2| ≤ r ^ 4 / R ^ 2 → |θ| ≤ 2 * r / R →
      ‖((Real.sqrt d)⁻¹ : ℝ) • Complex.exp ((θ : ℂ) * Complex.I) - (r⁻¹ : ℝ) • (1 : ℂ)‖ ≤
        C * min R⁻¹ r⁻¹ := by
  refine ⟨(2 + K) / κ + (κ⁻¹ + 1), by positivity, ?_⟩
  intro R r d θ hR hr hband hd herr hθ
  let C := (2 + K) / κ + (κ⁻¹ + 1)
  let a := (Real.sqrt d)⁻¹
  let b := r⁻¹
  let Z := Complex.exp ((θ : ℂ) * Complex.I)
  have hroot := Real.le_sqrt_of_sq_le hd
  have ha₀ : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hb₀ : 0 ≤ b := inv_nonneg.mpr hr.le
  have ha : a ≤ (κ * r)⁻¹ := inv_anti₀ (mul_pos hκ hr) hroot
  have hZ : ‖Z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hphase : ‖Z - 1‖ ≤ |θ| := by
    dsimp only [Z]
    rw [mul_comm, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hdiff : |a - b| ≤ (K / κ) * R⁻¹ := by
    calc
      _ ≤ |d - r ^ 2| / (κ * r ^ 3) := inverseSqrtDifference hκ hr hd
      _ ≤ (r ^ 4 / R ^ 2) / (κ * r ^ 3) := div_le_div_of_nonneg_right herr (by positivity)
      _ = (r / R) / κ * R⁻¹ := by field_simp
      _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ hR).mpr hband
  have hshift : a * |θ| ≤ (2 / κ) * R⁻¹ := by
    calc
      _ ≤ (κ * r)⁻¹ * (2 * r / R) := mul_le_mul ha hθ (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h₁ : ‖a • Z - b • (1 : ℂ)‖ ≤ C * R⁻¹ := by
    have hid : a • Z - b • (1 : ℂ) = a • (Z - 1) + (a - b) • (1 : ℂ) := by
      rw [smul_sub, sub_smul]
      abel
    rw [hid]
    calc
      _ ≤ a * ‖Z - 1‖ + |a - b| := by
        simpa only [norm_smul, Real.norm_of_nonneg ha₀, Real.norm_eq_abs, norm_one, mul_one] using
          norm_add_le (a • (Z - 1)) ((a - b) • (1 : ℂ))
      _ ≤ (2 / κ) * R⁻¹ + (K / κ) * R⁻¹ :=
        add_le_add ((mul_le_mul_of_nonneg_left hphase ha₀).trans hshift) hdiff
      _ = ((2 + K) / κ) * R⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h₂ : ‖a • Z - b • (1 : ℂ)‖ ≤ C * r⁻¹ := by
    calc
      _ ≤ a + b := by
        simpa only [norm_smul, hZ, norm_one, mul_one, Real.norm_of_nonneg ha₀,
          Real.norm_of_nonneg hb₀] using norm_sub_le (a • Z) (b • (1 : ℂ))
      _ ≤ (κ * r)⁻¹ + r⁻¹ := add_le_add_left ha _
      _ = (κ⁻¹ + 1) * r⁻¹ := by rw [mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  change ‖a • Z - b • (1 : ℂ)‖ ≤ C * min R⁻¹ r⁻¹
  rw [mul_min_of_nonneg _ _ (show 0 ≤ C by dsimp [C]; positivity)]
  exact le_min h₁ h₂

end Phi44.Proofs.W2
