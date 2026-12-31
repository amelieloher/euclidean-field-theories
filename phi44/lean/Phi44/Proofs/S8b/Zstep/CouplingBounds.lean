module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Variance and moment bounds for the stiffness coupling (paper line 2241) -/

open MeasureTheory
open scoped Topology

namespace Phi44.Proofs

/-- The product of a field increment and an exponential weight has
expectation proportional to the increment scale. Independence is unnecessary. -/
public theorem zstep_increment_exp_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U X : Ω → ℝ} {d V B : ℝ} (hd : 0 < d)
    (hU : Integrable (fun ω => U ω ^ 2) μ) (hUm : AEStronglyMeasurable U μ)
    (hX : Integrable (fun ω => Real.exp (2 * |X ω|)) μ) (hXm : AEStronglyMeasurable X μ)
    (hVar : (∫ ω, U ω ^ 2 ∂μ) ≤ V * d ^ 2)
    (hExp : (∫ ω, Real.exp (2 * |X ω|) ∂μ) ≤ B) :
    Integrable (fun ω => |U ω| * Real.exp |X ω|) μ ∧
      (∫ ω, |U ω| * Real.exp |X ω| ∂μ) ≤ d * (V + B) / 2 := by
  let G (ω : Ω) := (U ω ^ 2 / d + d * Real.exp (2 * |X ω|)) / 2
  let F (ω : Ω) := |U ω| * Real.exp |X ω|
  have hG : Integrable G μ := ((hU.div_const d).add (hX.const_mul d)).div_const 2
  have hmaj (ω : Ω) : F ω ≤ G ω := by
    have hn := sq_nonneg (|U ω| - d * Real.exp |X ω|)
    have he : Real.exp |X ω| ^ 2 = Real.exp (2 * |X ω|) := by
      rw [pow_two, ← Real.exp_add, two_mul]
    dsimp [F, G]
    apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
    apply (le_of_mul_le_mul_right ?_ hd)
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    rw [← he, ← sq_abs (U ω)]
    nlinarith only [hn]
  have hm : AEStronglyMeasurable F μ := by
    simpa only [F, Pi.mul_def, Real.norm_eq_abs] using
      hUm.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable hXm.norm)
  have hF : Integrable F μ := hG.mono' hm (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (show 0 ≤ F ω from mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
    exact hmaj ω)
  refine ⟨hF, (integral_mono hF hG hmaj).trans ?_⟩
  unfold G
  rw [integral_div, integral_add (hU.div_const _) (hX.const_mul _), integral_div, integral_const_mul]
  have h := (div_le_div_of_nonneg_right hVar hd.le)
  rw [pow_two, ← mul_assoc, mul_div_cancel_right₀ _ hd.ne'] at h
  have he := mul_le_mul_of_nonneg_left hExp hd.le
  linarith only [h, he]

end Phi44.Proofs
