module

public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space

/-! Exponential envelopes for the quantities integrated at paper line 1547. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothCont

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating an exponential gradient bound on the segment from zero. -/
public theorem exp_value_bound {f : E → ℝ} (hf : Differentiable ℝ f)
    {C a : ℝ} (h : ∀ z, ‖fderiv ℝ f z‖ ≤ C * Real.exp (a * ‖z‖)) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 ≤ b ∧ ∀ z, ‖f z‖ ≤ B * Real.exp (b * ‖z‖) := by
  let C' := max C 0
  let a' := max a 0
  have hC : 0 ≤ C' := le_max_right _ _
  have ha : 0 ≤ a' := le_max_right _ _
  refine ⟨‖f 0‖ + C', a' + 1, add_nonneg (norm_nonneg _) hC, by positivity, fun z => ?_⟩
  have hseg : ‖f z - f 0‖ ≤ C' * Real.exp (a' * ‖z‖) * ‖z‖ := by
    have hg := (convex_closedBall (0 : E) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun x _ => hf x) (C := C' * Real.exp (a' * ‖z‖)) (x := 0) (y := z) ?_
      (by simp) (by simp)
    · simpa only [sub_zero] using hg
    · intro w hw
      have hw' : ‖w‖ ≤ ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      exact (h w).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right (le_max_left a 0) (norm_nonneg w)).trans
            (mul_le_mul_of_nonneg_left hw' ha))) hC))
  have hone : 1 ≤ Real.exp ((a' + 1) * ‖z‖) := Real.one_le_exp (by positivity)
  have he : Real.exp (a' * ‖z‖) * Real.exp ‖z‖ = Real.exp ((a' + 1) * ‖z‖) := by
    rw [← Real.exp_add, add_mul, one_mul]
  calc
    ‖f z‖ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ C' * Real.exp (a' * ‖z‖) * Real.exp ‖z‖ + ‖f 0‖ * Real.exp ((a' + 1) * ‖z‖) :=
      add_le_add (hseg.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)))
        (le_mul_of_one_le_right (norm_nonneg _) hone)
    _ = _ := by rw [mul_assoc, he]; ring

omit [NormedSpace ℝ E] in
/-- An exponential bound implies square integrability under the stated
exponential moment hypotheses. -/
public theorem memLp_two_of_exp_bound [MeasurableSpace E] {μ : Measure E} {f : E → ℝ} {C a : ℝ}
    (hexp : ∀ b : ℝ, Integrable (fun z : E => Real.exp (b * ‖z‖)) μ)
    (hf : AEStronglyMeasurable f μ)
    (hb : ∀ z, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq hf).mpr (((hexp (2 * a)).const_mul (C ^ 2)).mono'
    (hf.pow 2) (ae_of_all _ fun z => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ = ‖f z‖ ^ 2 := (sq_abs _).symm
    _ ≤ (C * Real.exp (a * ‖z‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb z) 2
    _ = _ := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring

end Phi44.Proofs.SmoothCont
