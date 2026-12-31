module

public import SigmaModel.Proofs.Drift.TorusMatch.WindowWick
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stability of the finite Wick moments, L2231–L2240

A uniform pointwise error with a polynomial majorant passes through
the Gaussian mean and ordered connected covariance.
-/

public section

namespace SigmaModel.DriftTorusMatch

open MeasureTheory

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}

/-- An integrable pointwise majorant bounds the difference of the two means. -/
theorem mean_error {f g b : Z → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hb : Integrable b μ) (h : ∀ z, |f z - g z| ≤ b z) :
    |(∫ z, f z ∂μ) - ∫ z, g z ∂μ| ≤ ∫ z, b z ∂μ := by
  rw [← integral_sub hf hg]
  have hnorm := norm_integral_le_integral_norm (μ := μ) (fun z => f z - g z)
  simp only [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (integral_mono (hf.sub hg).abs hb h)

/-- Gaussian mean under a nonnegative majorant. -/
theorem mean_bound {f b : Z → ℝ} (hf : Integrable f μ) (hb : Integrable b μ)
    (h : ∀ z, |f z| ≤ b z) : |∫ z, f z ∂μ| ≤ ∫ z, b z ∂μ := by
  have he := norm_integral_le_integral_norm (μ := μ) f
  simp only [Real.norm_eq_abs] at he
  exact he.trans (integral_mono hf.abs hb h)

/-- Connected covariance is stable under two pointwise errors when the four
sample values are bounded by a common integrable majorant. -/
theorem covariance_error {f g p q b : Z → ℝ} {K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hb : ∀ z, 0 ≤ b z)
    (hb₁ : Integrable b μ) (hb₂ : Integrable (fun z => b z ^ 2) μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hfp : Integrable (fun z => f z * p z) μ)
    (hgq : Integrable (fun z => g z * q z) μ)
    (hgK : ∀ z, |g z| ≤ K*b z) (hpK : ∀ z, |p z| ≤ K*b z)
    (he₁ : ∀ z, |f z - g z| ≤ ε*b z) (he₂ : ∀ z, |p z - q z| ≤ ε*b z) :
    |((∫ z, f z * p z ∂μ) - (∫ z, f z ∂μ)*(∫ z, p z ∂μ)) -
      ((∫ z, g z * q z ∂μ) - (∫ z, g z ∂μ)*(∫ z, q z ∂μ))| ≤
      2*K*ε*((∫ z, b z ^ 2 ∂μ) + (∫ z, b z ∂μ)^2) := by
  have hbK := hb₁.const_mul K
  have hbε := hb₁.const_mul ε
  have hM := hb₂.const_mul (2*K*ε)
  have hpnt (z : Z) : |f z*p z - g z*q z| ≤ 2*K*ε*b z ^ 2 := by
    rw [show f z*p z - g z*q z = (f z-g z)*p z + g z*(p z-q z) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (he₁ z) (hpK z) (abs_nonneg _) (mul_nonneg hε (hb z))
    have h2 := mul_le_mul (hgK z) (he₂ z) (abs_nonneg _) (mul_nonneg hK (hb z))
    nlinarith only [h1,h2]
  have hprod := mean_error hfp hgq hM hpnt
  rw [integral_const_mul] at hprod
  have hfg := mean_error hf hg hbε he₁
  have hpq := mean_error hp hq hbε he₂
  have hpB := mean_bound hp hbK hpK
  have hgB := mean_bound hg hbK hgK
  simp only [integral_const_mul] at hfg hpq hpB hgB
  have hbmean : 0 ≤ ∫ z, b z ∂μ := integral_nonneg hb
  let F := ∫ z, f z ∂μ
  let G := ∫ z, g z ∂μ
  let P := ∫ z, p z ∂μ
  let Q := ∫ z, q z ∂μ
  have hm : |F*P - G*Q| ≤ 2*K*ε*(∫ z, b z ∂μ)^2 := by
    rw [show F*P-G*Q = (F-G)*P + G*(P-Q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hfg hpB (abs_nonneg _) (mul_nonneg hε hbmean)
    have h2 := mul_le_mul hgB hpq (abs_nonneg _) (mul_nonneg hK hbmean)
    change |F-G| * |P| + |G| * |P-Q| ≤ _
    nlinarith only [h1,h2]
  change |((∫ z, f z*p z ∂μ) - F*P) - ((∫ z, g z*q z ∂μ) - G*Q)| ≤ _
  rw [show ((∫ z, f z*p z ∂μ) - F*P) - ((∫ z, g z*q z ∂μ) - G*Q) =
    ((∫ z, f z*p z ∂μ) - ∫ z, g z*q z ∂μ) - (F*P-G*Q) by ring]
  exact (abs_sub _ _).trans (by
    calc
      _ ≤ _ := add_le_add hprod hm
      _ = _ := by ring)

end SigmaModel.DriftTorusMatch
