module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Interpolation of the `Lp` seminorm between the exponents `2` and `2p`

A general lemma for `CalWeightedAverage` (P2:L5048–5058, L5120–5124): for `p ≥ 2` and
`θ = 1/(p-1)` one has `‖f‖_p ≤ ‖f‖_2 ^ θ * ‖f‖_{2p} ^ (1 - θ)`. No assumption on the measure.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

/-- Log-convexity of the `Lp` seminorm between `2` and `2p`, evaluated at `p`. -/
theorem eLpNorm_le_two_rpow_mul_two_mul_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    {p : ℝ≥0} (hp : 2 ≤ p) :
    eLpNorm f p μ ≤
      eLpNorm f 2 μ ^ (1 / ((p : ℝ) - 1)) *
        eLpNorm f (2 * p : ℝ≥0∞) μ ^ (1 - 1 / ((p : ℝ) - 1)) := by
  rcases hp.eq_or_lt with rfl | hlt
  · norm_num
  have h2 : (2 : ℝ) < p := by exact_mod_cast hlt
  set θ : ℝ := 1 / ((p : ℝ) - 1) with hθ
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : 0 < 1 - θ := by
    have : θ < 1 := by rw [hθ, div_lt_one hp1]; linarith
    linarith
  have hp0 : (0 : ℝ) < p := by linarith
  set P : ℝ≥0∞ := ENNReal.ofReal (2 / θ) with hP
  set Q : ℝ≥0∞ := ENNReal.ofReal (2 * p / (1 - θ)) with hQ
  have htriple : ENNReal.HolderTriple P Q (p : ℝ≥0∞) := by
    refine ⟨?_⟩
    rw [hP, hQ, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hne : (p : ℝ) - 1 - 1 ≠ 0 := by
      have : (0 : ℝ) < (p : ℝ) - 1 - 1 := by linarith
      exact this.ne'
    rw [hθ]
    field_simp
    ring
  have hPθ : P * ENNReal.ofReal θ = 2 := by
    rw [hP, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hθ0.ne']
    norm_num
  have hQθ : Q * ENNReal.ofReal (1 - θ) = 2 * p := by
    rw [hQ, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hθ1.ne',
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
    norm_num
  have hg : AEStronglyMeasurable (fun x => ‖f x‖ ^ θ) μ :=
    (hf.norm.aemeasurable.pow_const θ).aestronglyMeasurable
  have hh : AEStronglyMeasurable (fun x => ‖f x‖ ^ (1 - θ)) μ :=
    (hf.norm.aemeasurable.pow_const (1 - θ)).aestronglyMeasurable
  have hmul : (fun x => ‖f x‖ ^ θ * ‖f x‖ ^ (1 - θ)) = fun x => ‖f x‖ := by
    funext x
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num), add_sub_cancel, Real.rpow_one]
  have hH := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := P) (q := Q)
    (r := (p : ℝ≥0∞)) (fun a b : ℝ => a * b) 1 continuous_mul hg hh
    (ae_of_all _ fun x => by simp)
  rw [hmul, eLpNorm_norm _ hf, ENNReal.coe_one, one_mul, eLpNorm_norm_rpow f hf hθ0,
    eLpNorm_norm_rpow f hf hθ1, hPθ, hQθ] at hH
  exact hH

end SigmaModel
