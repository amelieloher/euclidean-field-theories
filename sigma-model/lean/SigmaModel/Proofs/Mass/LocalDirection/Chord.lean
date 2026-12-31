module

public import SigmaModel.Proofs.Mass.LocalDirection.Estimates

/-! L6264–L6266: the triangle inequality through the microscopic mean directions. -/

public section

namespace SigmaModel.MassLocalDirection

open MeasureTheory
open scoped ENNReal

theorem chord_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f g u v : Ω → E) :
    eLpNorm (fun q => f q - g q) p μ ≤
      eLpNorm (fun q => f q - u q) p μ + eLpNorm (fun q => u q - v q) p μ +
        eLpNorm (fun q => g q - v q) p μ := by
  have he : (fun q => f q - g q) = (f - u) + (u - v) + -(g - v) := by
    funext q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    abel
  rw [he]
  refine (eLpNorm_add_le hp).trans ?_
  rw [eLpNorm_neg]
  change eLpNorm ((f - u) + (u - v)) p μ + eLpNorm (g - v) p μ ≤
    eLpNorm (f - u) p μ + eLpNorm (u - v) p μ + eLpNorm (g - v) p μ
  exact add_le_add (eLpNorm_add_le hp) le_rfl

theorem inv_le_chord_scale {b : ℝ} (hb : 1 ≤ b) (k : ℕ) :
    1 / b ≤ Real.sqrt ((1 + (k : ℝ)) / b) := by
  have hb' : 0 < b := by linarith
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  have h : 0 ≤ (k : ℝ) := by positivity
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hb']
  nlinarith [mul_nonneg h (sq_nonneg b), mul_nonneg (sub_nonneg.mpr hb) hb'.le]

end SigmaModel.MassLocalDirection
