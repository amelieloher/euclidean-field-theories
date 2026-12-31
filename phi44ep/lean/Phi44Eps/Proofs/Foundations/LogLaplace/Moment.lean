module

public import Phi44Eps.Proofs.Foundations.LogLaplace.Weight
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Moments with an exponential weight

For finitely many random variables `Y_j` with all exponential moments, `θ ↦ ∫ exp(∑_j θ_j Y_j) H dμ` is smooth for every `H` that is bounded by a power of `∑_j |Y_j|`, and its
derivative in the direction `e_j` is the same integral with `H Y_j` in place of `H`. Ported from phi44, `Proofs/Foundations/Fnd/Cumul/Laplace.lean`.
-/

open Finset MeasureTheory
open scoped ContDiff Topology

namespace Phi44Eps.Proofs.LogLaplace

section Smooth

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (Y : J → Ω → ℝ) (μ : Measure Ω)

/-- `∫ exp(∑_j θ_j Y_j) H dμ`. -/
@[expose] public noncomputable def moment (H : Ω → ℝ) (θ : J → ℝ) : ℝ :=
  ∫ x, Real.exp (∑ j, θ j * Y j x) * H x ∂μ

variable {Y μ}

/-- The weighted moments exist. -/
public theorem integrable_moment (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    {H : Ω → ℝ} (hH : AEMeasurable H μ) (n : ℕ) (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) (θ : J → ℝ) :
    Integrable (fun x => Real.exp (∑ j, θ j * Y j x) * H x) μ := by
  refine ((hexp (‖θ‖ + 1)).const_mul (n.factorial : ℝ)).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (weight_bound Y θ x) (hB x) (norm_nonneg _) (Real.exp_pos _).le).trans
    (exp_times_pow_bound _ (totalAbs_nonneg Y x) n _)

omit [MeasurableSpace Ω] in
private theorem norm_mul_bound {H : Ω → ℝ} {n : ℕ} (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) (j : J) (x : Ω) :
    ‖H x * Y j x‖ ≤ totalAbs Y x ^ (n + 1) := by
  rw [norm_mul, pow_succ]
  exact mul_le_mul (hB x) (abs_le_totalAbs Y x j) (norm_nonneg _) (pow_nonneg (totalAbs_nonneg Y x) _)

/-- The derivative in `θ` of the integrand. -/
private noncomputable def slope (Y : J → Ω → ℝ) (H : Ω → ℝ) (η : J → ℝ) (x : Ω) : (J → ℝ) →L[ℝ] ℝ :=
  (Real.exp (∑ j, η j * Y j x) * H x) • observable Y x

private theorem slope_aestronglyMeasurable (hY : ∀ j, AEMeasurable (Y j) μ) {H : Ω → ℝ} (hH : AEMeasurable H μ) (η : J → ℝ) :
    AEStronglyMeasurable (slope Y H η) μ := by
  have hw : AEMeasurable (fun x => Real.exp (∑ j, η j * Y j x) * H x) μ := by fun_prop
  have ho : AEStronglyMeasurable (observable Y) μ :=
    aestronglyMeasurable_fun_sum _ fun j _ => (hY j).aestronglyMeasurable.smul_const _
  exact hw.aestronglyMeasurable.smul ho

omit [MeasurableSpace Ω] in
private theorem slope_bound {H : Ω → ℝ} (n : ℕ) (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) (θ η : J → ℝ)
    (hη : η ∈ Metric.ball θ 1) (x : Ω) :
    ‖slope Y H η x‖ ≤ ((n + 1).factorial : ℝ) * Real.exp ((‖θ‖ + 1 + 1) * totalAbs Y x) := by
  have hηb : ‖η‖ ≤ ‖θ‖ + 1 := by
    have hh := Metric.mem_ball.mp hη
    rw [dist_eq_norm] at hh
    calc
      ‖η‖ = ‖(η - θ) + θ‖ := by rw [sub_add_cancel]
      _ ≤ ‖η - θ‖ + ‖θ‖ := norm_add_le _ _
      _ ≤ ‖θ‖ + 1 := by linarith
  have hb := (weight_bound Y η x).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hηb (totalAbs_nonneg Y x)))
  rw [slope, norm_smul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (Real.exp ((‖θ‖ + 1) * totalAbs Y x) * totalAbs Y x ^ n) * totalAbs Y x :=
      mul_le_mul (mul_le_mul hb (hB x) (norm_nonneg _) (Real.exp_pos _).le)
        (norm_observable_le Y x) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (totalAbs_nonneg Y x) _))
    _ ≤ _ := by
      rw [mul_assoc, ← pow_succ]
      exact exp_times_pow_bound _ (totalAbs_nonneg Y x) (n + 1) _

omit [MeasurableSpace Ω] in
private theorem integrand_hasFDerivAt (H : Ω → ℝ) (x : Ω) (η : J → ℝ) :
    HasFDerivAt (fun η : J → ℝ => Real.exp (∑ j, η j * Y j x) * H x) (slope Y H η x) η := by
  have h := ((observable Y x).hasFDerivAt (x := η)).exp.mul_const (H x)
  simp only [observable_apply] at h
  exact h.congr_fderiv (by rw [slope, smul_smul, mul_comm (H x)])

private theorem integral_slope (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    {H : Ω → ℝ} (hH : AEMeasurable H μ) (n : ℕ) (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) (θ : J → ℝ)
    (hi : Integrable (slope Y H θ) μ) :
    ∫ x, slope Y H θ x ∂μ =
      ∑ j, moment Y μ (fun x => H x * Y j x) θ • (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.ext fun d => ?_
  rw [ContinuousLinearMap.integral_apply hi]
  simp only [_root_.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, moment, slope, observable_apply, ← integral_mul_const]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · intro j _
    exact (integrable_moment hY hexp (hH.mul (hY j)) (n + 1) (norm_mul_bound hB j) θ).mul_const _

/-- The derivative of a weighted moment. -/
public theorem moment_hasFDerivAt (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    {H : Ω → ℝ} (hH : AEMeasurable H μ) (n : ℕ) (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) (θ : J → ℝ) :
    HasFDerivAt (moment Y μ H)
      (∑ j, moment Y μ (fun x => H x * Y j x) θ • (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ)) θ := by
  have hbi := (hexp (‖θ‖ + 1 + 1)).const_mul ((n + 1).factorial : ℝ)
  have hiD : Integrable (slope Y H θ) μ := hbi.mono' (slope_aestronglyMeasurable hY hH θ)
    (.of_forall (slope_bound n hB θ θ (Metric.mem_ball_self zero_lt_one)))
  rw [← integral_slope hY hexp hH n hB θ hiD]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (Metric.ball_mem_nhds θ zero_lt_one)
    (.of_forall fun η => (integrable_moment hY hexp hH n hB η).aestronglyMeasurable)
    (integrable_moment hY hexp hH n hB θ) (slope_aestronglyMeasurable hY hH θ)
    (.of_forall fun x η hη => slope_bound n hB θ η hη x) hbi
    (.of_forall fun x η _ => integrand_hasFDerivAt H x η)

/-- The derivative of a weighted moment in the direction `e_j`, along the line. -/
public theorem moment_hasDerivAt [DecidableEq J] (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    {H : Ω → ℝ} (hH : AEMeasurable H μ) (n : ℕ) (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) (θ : J → ℝ) (j : J) :
    HasDerivAt (fun t : ℝ => moment Y μ H (θ + t • Pi.single j 1)) (moment Y μ (fun x => H x * Y j x) θ) 0 := by
  have hline : HasDerivAt (fun t : ℝ => θ + t • (Pi.single j 1 : J → ℝ)) (Pi.single j 1) 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : J → ℝ)).const_add θ).congr_deriv (one_smul ℝ _)
  refine ((moment_hasFDerivAt hY hexp hH n hB θ).comp_hasDerivAt_of_eq 0 hline (by simp)).congr_deriv ?_
  simp [_root_.sum_apply, Pi.single_apply]

/-- The weighted moments are smooth. -/
public theorem moment_contDiff (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    (H : Ω → ℝ) (hH : AEMeasurable H μ) (n : ℕ) (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) :
    ContDiff ℝ ∞ (moment Y μ H) := by
  apply contDiff_infty.mpr
  intro N
  induction N generalizing H n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun θ =>
      (moment_hasFDerivAt hY hexp hH n hB θ).continuousAt)
  | succ N ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, ContDiff.sum fun j _ => ?_, moment_hasFDerivAt hY hexp hH n hB⟩
    exact (ih _ (hH.mul (hY j)) _ (norm_mul_bound hB j)).smul contDiff_const

end Smooth

end Phi44Eps.Proofs.LogLaplace
