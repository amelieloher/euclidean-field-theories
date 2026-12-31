module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-! Differentiation of a linear tilt of a Gaussian law against a bounded measurable test. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Phi44.Proofs.NoiseScore

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem integrable_exp_norm (μ : Measure (Y → ℝ)) [IsGaussian μ] (a : ℝ) :
    Integrable (fun x => Real.exp (a * ‖x‖)) μ := by
  obtain ⟨β, hβ, hβI⟩ := IsGaussian.exists_integrable_exp_sq μ
  refine (hβI.const_mul (Real.exp (a ^ 2 / (4 * β)))).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, Real.exp_le_exp]
  rw [← sub_le_iff_le_add]
  apply (le_div_iff₀ (show 0 < 4 * β by positivity)).mpr
  nlinarith only [sq_nonneg (2 * β * ‖x‖ - a)]

/-- The derivative at zero of the unnormalized linear tilt, evaluated in any direction. -/
public theorem linear_tilt_derivative (μ : Measure (Y → ℝ)) [IsGaussian μ]
    (L : (Y → ℝ) →L[ℝ] ((X → ℝ) →L[ℝ] ℝ)) (F : (Y → ℝ) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, ‖F x‖ ≤ B) :
    ∃ D : (X → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun m => ∫ x, Real.exp (L x m) * F x ∂μ) D 0 ∧
        ∀ v, D v = ∫ x, F x * L x v ∂μ := by
  let G (m : X → ℝ) (x : Y → ℝ) := Real.exp (L x m) * F x
  let G' (m : X → ℝ) (x : Y → ℝ) := (Real.exp (L x m) * F x) • L x
  have hm (m : X → ℝ) : Measurable (fun x => L x m) :=
    ((ContinuousLinearMap.apply ℝ ℝ m).comp L).continuous.measurable
  have hg (m : X → ℝ) : Measurable (G m) := (hm m).exp.mul hF
  have hg' (m : X → ℝ) : Measurable (G' m) := (hg m).smul L.continuous.measurable
  have hd (m : X → ℝ) (x : Y → ℝ) :
      HasFDerivAt (fun u => G u x) (G' m x) m := by
    simpa only [G, G', mul_comm, mul_smul] using ((L x).hasFDerivAt.exp.mul_const (F x))
  have hb (m : X → ℝ) (hm' : m ∈ Metric.ball 0 1) (x : Y → ℝ) :
      ‖G' m x‖ ≤ B * Real.exp ((2 * ‖L‖) * ‖x‖) := by
    have hm1 : ‖m‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hm')
    have hx : L x m ≤ ‖L‖ * ‖x‖ := calc
      _ ≤ ‖L x m‖ := le_abs_self _
      _ ≤ ‖L x‖ * ‖m‖ := (L x).le_opNorm m
      _ ≤ ‖L x‖ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hm1 (norm_nonneg (L x))
      _ ≤ _ := L.le_opNorm x
    have hLx : ‖L x‖ ≤ Real.exp (‖L‖ * ‖x‖) :=
      (L.le_opNorm x).trans (by linarith only [Real.add_one_le_exp (‖L‖ * ‖x‖)])
    simp only [G', norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (Real.exp (‖L‖ * ‖x‖) * B) * Real.exp (‖L‖ * ‖x‖) :=
        mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hx) (hbound x)
          (norm_nonneg _) (Real.exp_nonneg _)) hLx (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_comm _ B, mul_assoc, ← Real.exp_add, ← two_mul, mul_assoc]
  have hGi : Integrable (G 0) μ := by
    refine Integrable.of_bound (hg _).aestronglyMeasurable B (Eventually.of_forall fun x => ?_)
    simpa only [G, map_zero, Real.exp_zero, one_mul] using hbound x
  have hmajor := (integrable_exp_norm μ (2 * ‖L‖)).const_mul B
  have hGi' : Integrable (G' 0) μ :=
    hmajor.mono' (hg' _).aestronglyMeasurable
      (Eventually.of_forall (hb 0 (Metric.mem_ball_self zero_lt_one)))
  refine ⟨∫ x, G' 0 x ∂μ, ?_, fun v => ?_⟩
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds _ zero_lt_one)
      (Eventually.of_forall fun m => (hg m).aestronglyMeasurable) hGi
      (hg' _).aestronglyMeasurable (Eventually.of_forall fun x m hm' => hb m hm' x)
      hmajor (Eventually.of_forall fun x m _ => hd m x)
  · rw [ContinuousLinearMap.integral_apply hGi']
    simp only [G', map_zero, Real.exp_zero, one_mul, smul_apply, smul_eq_mul]

end Phi44.Proofs.NoiseScore
