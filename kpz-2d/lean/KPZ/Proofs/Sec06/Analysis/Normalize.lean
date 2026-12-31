module

public import KPZ.Statements.Sec06.Analysis
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The variation estimate for a normalized density in Section 6. -/

namespace KPZ

open MeasureTheory

public theorem normalizeDensity_partVariation : NormalizeDensity.partVariation.Stmt := by
  intro X _ μ _ q hq hnon hpos
  let M := ∫ x, q x ∂μ
  have hm : 0 < M := hpos
  have h1 : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const _
  have hscaled : Integrable (fun x => q x / M) μ := hq.div_const _
  have hmass : (∫ x, q x / M ∂μ) = 1 := by
    rw [integral_div]
    exact div_self hm.ne'
  have habs : |1 - M| ≤ ∫ x, |q x - 1| ∂μ := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun x => q x - 1)
    rw [integral_sub hq h1] at h
    simpa [Real.norm_eq_abs, abs_sub_comm] using h
  change (∫ x, |q x / M - 1| ∂μ) ≤ _
  calc
    _ ≤ ∫ x, |1 - M| * (q x / M) + |q x - 1| ∂μ := by
      apply integral_mono_ae (hscaled.sub h1).abs
        ((hscaled.const_mul _).add (hq.sub h1).abs)
      filter_upwards [hnon] with x hx
      have he : q x / M - 1 = (1 - M) * (q x / M) + (q x - 1) := by
        field_simp; ring
      change |q x / M - 1| ≤ |1 - M| * (q x / M) + |q x - 1|
      rw [he]
      exact (abs_add_le ..).trans_eq (by
        rw [abs_mul, abs_of_nonneg (div_nonneg hx hm.le)])
    _ = |1 - M| + ∫ x, |q x - 1| ∂μ := by
      have hd : Integrable (fun x => |q x - 1|) μ := (hq.sub h1).abs
      rw [integral_add (hscaled.const_mul _) hd, integral_const_mul, hmass, mul_one]
    _ ≤ _ := by linarith only [habs]

end KPZ
