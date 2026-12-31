module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Covariance
import Phi44Eps.Proofs.Foundations.LogLaplace.Weight
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The derivative of a mean along a family of exponential weights

Paper `paper/phi44eps.tex`, e.obs.deriv (line 6225). Let `μ_k` be probability laws such that `μ_{h+k}` has the density proportional to `e^{⟨Ak,Y⟩}` for the law `μ_h`, for all `k`. Then for every
`F ∈ L²(μ_h)` the mean of `F` is differentiable at `h`, and its gradient is `Aᵀ cov_{μ_h}(Y,F)` (`differentiableAt_mean`). All exponential moments of `Y` exist, because the weights are integrable;
so `F ∈ L²` is enough to differentiate under the integral sign.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44Eps.Proofs.MeanDeriv

open LogLaplace

section Weight

variable {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {Y : J → Ω → ℝ} {μ : Measure Ω}

/-- Differentiation at `θ = 0` under the integral sign, for a square integrable function. -/
private theorem hasFDerivAt_integral_exp (hY : ∀ j, AEMeasurable (Y j) μ) (hexp : ∀ θ : J → ℝ, Integrable (fun x => Real.exp (∑ j, θ j * Y j x)) μ) {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    HasFDerivAt (fun θ : J → ℝ => ∫ x, Real.exp (observable Y x θ) * F x ∂μ)
      (∫ x, F x • observable Y x ∂μ) 0 ∧ Integrable (fun x => F x • observable Y x) μ := by
  have hT (a : ℝ) := integrable_exp_totalAbs Y hY hexp a
  have hO : AEStronglyMeasurable (fun x => observable Y x) μ := by
    unfold observable
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hY j).aestronglyMeasurable.smul_const _
  have hW (θ : J → ℝ) : AEStronglyMeasurable (fun x => Real.exp (observable Y x θ)) μ := by
    simp only [observable_apply]
    exact (hexp θ).aestronglyMeasurable
  have hE : MemLp (fun x => Real.exp (2 * totalAbs Y x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hT 2).aestronglyMeasurable).2 ((hT 4).congr (.of_forall fun x => ?_))
    change _ = Real.exp (2 * totalAbs Y x) ^ 2
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hB : Integrable (fun x => ‖F x‖ * Real.exp (2 * totalAbs Y x)) μ := hF.norm.integrable_mul hE
  have hle (x : Ω) : ‖observable Y x‖ ≤ Real.exp (totalAbs Y x) := (norm_observable_le Y x).trans (by linarith [Real.add_one_le_exp (totalAbs Y x)])
  have hw (x : Ω) {θ : J → ℝ} (hθ : θ ∈ Metric.ball (0 : J → ℝ) 1) : Real.exp (observable Y x θ) ≤ Real.exp (totalAbs Y x) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans (((observable Y x).le_opNorm θ).trans ?_))
    have h1 : ‖θ‖ ≤ 1 := by simpa using (Metric.mem_ball.1 hθ).le
    exact (mul_le_mul (norm_observable_le Y x) h1 (norm_nonneg _) (totalAbs_nonneg Y x)).trans_eq (mul_one _)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := (0 : J → ℝ)) (s := Metric.ball 0 1)
    (F := fun θ x => Real.exp (observable Y x θ) * F x) (F' := fun θ x => (Real.exp (observable Y x θ) * F x) • observable Y x)
    (bound := fun x => ‖F x‖ * Real.exp (2 * totalAbs Y x)) (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun θ => (hW θ).mul hF.aestronglyMeasurable) ?_ (((hW 0).mul hF.aestronglyMeasurable).smul hO) (.of_forall fun x θ hθ => ?_) hB (.of_forall fun x θ _ => ?_)
  · simp only [map_zero, Real.exp_zero, one_mul] at key
    refine ⟨key, hB.mono' (hF.aestronglyMeasurable.smul hO) (.of_forall fun x => ?_)⟩
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((hle x).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    linarith [totalAbs_nonneg Y x]
  · have h1 : MemLp (fun x => Real.exp (observable Y x 0)) 2 μ := by
      refine (memLp_two_iff_integrable_sq (hW 0)).2 ?_
      have h2 := hT 0
      simpa using h2
    exact h1.integrable_mul hF
  · rw [norm_smul, norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp]
    calc Real.exp (observable Y x θ) * ‖F x‖ * ‖observable Y x‖ ≤ Real.exp (totalAbs Y x) * ‖F x‖ * Real.exp (totalAbs Y x) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hw x hθ) (norm_nonneg _)) (hle x) (norm_nonneg _) (by positivity)
      _ = ‖F x‖ * Real.exp (2 * totalAbs Y x) := by
          rw [two_mul, Real.exp_add]
          ring
  · refine (((observable Y x).hasFDerivAt (x := θ)).exp.mul_const (F x)).congr_fderiv ?_
    rw [smul_smul, mul_comm]

/-- The derivative at `θ = 0` of the mean of `F ∈ L²(μ)` for the laws with the density proportional to `e^{⟨θ,Y⟩}`. -/
private theorem hasFDerivAt_mean_tilted [IsProbabilityMeasure μ] (hY : ∀ j, AEMeasurable (Y j) μ) (hexp : ∀ θ : J → ℝ, Integrable (fun x => Real.exp (∑ j, θ j * Y j x)) μ)
    {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    ∃ L : (J → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun θ : J → ℝ => ∫ x, F x ∂μ.tilted fun x => ∑ j, θ j * Y j x) L 0 ∧ ∀ θ, L θ = ∑ j, θ j * cov[Y j, F; μ] := by
  obtain ⟨h1, i1⟩ := hasFDerivAt_integral_exp hY hexp hF
  obtain ⟨h2, i2⟩ := hasFDerivAt_integral_exp hY hexp (memLp_const (1 : ℝ))
  have hT (a : ℝ) := integrable_exp_totalAbs Y hY hexp a
  have hY2 (j : J) : MemLp (Y j) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hY j).aestronglyMeasurable).2 ((hT 2).mono' ((hY j).aestronglyMeasurable.pow 2) (.of_forall fun x => ?_))
    have h3 := abs_le_totalAbs Y x j
    have h4 : |Y j x| ≤ Real.exp (totalAbs Y x) := h3.trans (by linarith [Real.add_one_le_exp (totalAbs Y x)])
    rw [Real.norm_eq_abs, abs_pow, two_mul, Real.exp_add, pow_two]
    exact mul_le_mul h4 h4 (abs_nonneg _) (Real.exp_pos _).le
  have e : (fun θ : J → ℝ => ∫ x, F x ∂μ.tilted fun x => ∑ j, θ j * Y j x) =
      fun θ => (∫ x, Real.exp (observable Y x θ) * F x ∂μ) * (∫ x, Real.exp (observable Y x θ) * 1 ∂μ)⁻¹ := by
    funext θ
    rw [integral_tilted, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [observable_apply, mul_one, smul_eq_mul]
    ring
  have h0 : ∫ x, Real.exp (observable Y x 0) * 1 ∂μ = 1 := by simp
  have h0' : ∫ x, Real.exp (observable Y x 0) * F x ∂μ = ∫ x, F x ∂μ := by simp
  have h3 := h1.mul ((hasDerivAt_inv (by rw [h0]; exact one_ne_zero)).comp_hasFDerivAt (0 : J → ℝ) h2)
  refine ⟨_, h3.congr_of_eventuallyEq (.of_forall fun θ => congrFun e θ), fun θ => ?_⟩
  have a1 : (∫ x, F x • observable Y x ∂μ) θ = ∑ j, θ j * ∫ x, Y j x * F x ∂μ := by
    rw [ContinuousLinearMap.integral_apply i1]
    simp only [smul_apply, observable_apply, smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => (((hY2 j).integrable_mul hF).const_mul (θ j)).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have a2 : (∫ x, (1 : ℝ) • observable Y x ∂μ) θ = ∑ j, θ j * ∫ x, Y j x ∂μ := by
    rw [ContinuousLinearMap.integral_apply i2]
    simp only [one_smul, observable_apply]
    rw [integral_finsetSum _ fun j _ => ((hY2 j).integrable one_le_two).const_mul (θ j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have a3 : ∑ j, θ j * ((∫ x, Y j x ∂μ) * ∫ x, F x ∂μ) = (∫ x, F x ∂μ) * ∑ j, θ j * ∫ x, Y j x ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h0, h0', add_apply, smul_apply, smul_eq_mul, a1, a2, covariance_eq_sub (hY2 _) hF, Pi.mul_apply, Function.comp_apply, mul_sub, Finset.sum_sub_distrib, a3]
  ring

end Weight

/-- **The derivative of a mean.** If `μ_{h+k}` is `μ_h` with the weight `e^{⟨Ak,Y⟩}`, normalised, for all `k`, and `A` is invertible, then for `F ∈ L²(μ_h)` the mean `k ↦ ∫ F dμ_k` is differentiable at `h`
and its gradient is `Aᵀ cov(Y,F)`. -/
theorem differentiableAt_mean {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X] {μ : (X → ℝ) → Measure Ω} {h : X → ℝ} (hP : ∀ k, IsProbabilityMeasure (μ k)) {A : Matrix X X ℝ}
    (hA : IsUnit A.det) {Y : Ω → X → ℝ} (hY : Measurable Y) (hμ : ∀ k, μ (h + k) = (μ h).tilted fun ω => (A *ᵥ k) ⬝ᵥ Y ω) {F : Ω → ℝ} (hF : MemLp F 2 (μ h)) :
    DifferentiableAt ℝ (fun k => ∫ ω, F ω ∂μ k) h ∧ spinGradient (fun k => ∫ ω, F ω ∂μ k) h = Aᵀ *ᵥ fun x => cov[fun ω => Y ω x, F; μ h] := by
  have hexp (θ : X → ℝ) : Integrable (fun ω => Real.exp (∑ x, θ x * Y ω x)) (μ h) := by
    by_contra hn
    have h1 := hμ (A⁻¹ *ᵥ θ)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec, tilted_of_not_integrable (by exact hn)] at h1
    have h2 := hP (h + A⁻¹ *ᵥ θ)
    rw [h1] at h2
    exact h2.ne_zero _ rfl
  have hPh := hP h
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_mean_tilted (Y := fun x ω => Y ω x) (fun x => (measurable_pi_apply x |>.comp hY).aemeasurable) hexp hF
  let B : (X → ℝ) →L[ℝ] (X → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  have hB (k : X → ℝ) : B k = A *ᵥ k := rfl
  have hi : HasFDerivAt (fun k => B (k - h)) B h := by
    simp only [map_sub]
    exact B.hasFDerivAt.sub_const (B h)
  have hL0 : HasFDerivAt (fun θ : X → ℝ => ∫ ω, F ω ∂(μ h).tilted fun ω => ∑ x, θ x * Y ω x) L (B (h - h)) := by
    rw [sub_self, map_zero]
    exact hL
  have key : HasFDerivAt (fun k => ∫ ω, F ω ∂μ k) (L.comp B) h := by
    refine (hL0.comp h hi).congr_of_eventuallyEq (.of_forall fun k => ?_)
    have h1 := hμ (k - h)
    rw [add_sub_cancel] at h1
    simp only [h1, Function.comp_apply, hB]
    rfl
  refine ⟨key.differentiableAt, funext fun y => ?_⟩
  rw [spinGradient, key.fderiv, ContinuousLinearMap.comp_apply, hL', hB]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Phi44Eps.Proofs.MeanDeriv
