module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiating bounded exponential moments

Analytic preparation for `JointCumulantDerivative` at L6514–6519 and L6542–6547.
The differentiation under the integral follows the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Cumul/Laplace.lean`, with complex parameters
and constant majorants.
-/

public section

open Finset MeasureTheory
open scoped Topology

namespace SigmaModel.Bg.Cumulants

noncomputable section

variable {Ω J : Type*} [Fintype J] (X : J → Ω → ℂ)

private def observable (x : Ω) : (J → ℂ) →L[ℂ] ℂ :=
  ∑ j, X j x • ContinuousLinearMap.proj j

private theorem observable_apply (x : Ω) (t : J → ℂ) :
    observable X x t = ∑ j, t j * X j x := by
  simp only [observable, _root_.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

private theorem observable_norm_le {B : ℝ} (hB : 0 ≤ B) (hX : ∀ j x, ‖X j x‖ ≤ B)
    (x : Ω) : ‖observable X x‖ ≤ Fintype.card J * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro t
  rw [observable_apply]
  calc
    _ ≤ ∑ j, ‖t j * X j x‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, ‖t‖ * B := by
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm t j) (hX j x) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_left_comm, mul_comm, mul_assoc]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

@[expose] def laplaceMoment (G : Ω → ℂ) (t : J → ℂ) : ℂ :=
  ∫ x, Complex.exp (∑ j, t j * X j x) * G x ∂μ

theorem laplaceMoment_integrable (hX : ∀ j, Measurable (X j))
    {B A : ℝ} (hB : 0 ≤ B) (hXB : ∀ j x, ‖X j x‖ ≤ B)
    {G : Ω → ℂ} (hG : Measurable G) (hGA : ∀ x, ‖G x‖ ≤ A) (t : J → ℂ) :
    Integrable (fun x => Complex.exp (∑ j, t j * X j x) * G x) μ := by
  have hm : Measurable (fun x => Complex.exp (∑ j, t j * X j x) * G x) := by fun_prop
  refine (integrable_const (Real.exp (Fintype.card J * B * ‖t‖) * A)).mono'
    hm.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_mul, ← observable_apply]
  have hb := (observable X x).le_opNorm t |>.trans
    (mul_le_mul_of_nonneg_right (observable_norm_le X hB hXB x) (norm_nonneg _))
  exact mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hb))
    (hGA x) (norm_nonneg _) (Real.exp_nonneg _)

theorem laplaceMoment_hasFDerivAt (hX : ∀ j, Measurable (X j))
    {B A : ℝ} (hB : 0 ≤ B) (hXB : ∀ j x, ‖X j x‖ ≤ B)
    {G : Ω → ℂ} (hG : Measurable G) (hGA : ∀ x, ‖G x‖ ≤ A) (t : J → ℂ) :
    HasFDerivAt (laplaceMoment X μ G)
      (∑ j, laplaceMoment X μ (fun x => G x * X j x) t •
        (ContinuousLinearMap.proj j : (J → ℂ) →L[ℂ] ℂ)) t := by
  let C := (Fintype.card J : ℝ) * B
  let D (s : J → ℂ) (x : Ω) :=
    (Complex.exp (observable X x s) * G x) • observable X x
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm : AEStronglyMeasurable (D t) μ := by
    apply Measurable.aestronglyMeasurable
    simp only [D, observable]
    fun_prop
  have hb (s : J → ℂ) (hs : s ∈ Metric.ball t 1) (x : Ω) :
      ‖D s x‖ ≤ Real.exp (C * (‖t‖ + 1)) * A * C := by
    have hs' : ‖s‖ ≤ ‖t‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      calc
        ‖s‖ = ‖(s - t) + t‖ := by rw [sub_add_cancel]
        _ ≤ ‖s - t‖ + ‖t‖ := norm_add_le _ _
        _ ≤ ‖t‖ + 1 := by linarith
    have ho := observable_norm_le X hB hXB x
    have hsC : ‖observable X x s‖ ≤ C * (‖t‖ + 1) :=
      ((observable X x).le_opNorm s).trans
        (mul_le_mul ho hs' (norm_nonneg _) hC)
    rw [show D s x = _ from rfl, norm_smul, norm_mul]
    exact mul_le_mul (mul_le_mul
      ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hsC))
      (hGA x) (norm_nonneg _) (Real.exp_nonneg _)) ho (norm_nonneg _)
      (mul_nonneg (Real.exp_nonneg _) ((norm_nonneg (G x)).trans (hGA x)))
  have hD : Integrable (D t) μ :=
    (integrable_const _).mono' hm (.of_forall fun x => hb t (Metric.mem_ball_self zero_lt_one) x)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (F := fun s x => Complex.exp (∑ j, s j * X j x) * G x) (F' := D)
    (Metric.ball_mem_nhds t zero_lt_one)
    (.of_forall fun s => (laplaceMoment_integrable X μ hX hB hXB hG hGA s).aestronglyMeasurable)
    (laplaceMoment_integrable X μ hX hB hXB hG hGA t) hm
    (.of_forall fun x s hs => hb s hs x) (integrable_const _)
    (.of_forall fun x s _ => by
      have he := ((observable X x).hasFDerivAt (x := s)).cexp.mul_const (G x)
      simp_rw [← observable_apply]
      simpa only [D, mul_smul, mul_comm] using he)
  change HasFDerivAt (laplaceMoment X μ G) _ t at hd
  convert hd using 1
  ext d
  rw [ContinuousLinearMap.integral_apply hD]
  simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, laplaceMoment, D, observable_apply, ← integral_mul_const]
  rw [← integral_finsetSum]
  · congr 1
    funext x
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · intro j _
    exact (laplaceMoment_integrable X μ hX hB hXB (hG.mul (hX j)) (A := A * B)
      (fun x => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hGA x) (hXB j x) (norm_nonneg _) ((norm_nonneg _).trans (hGA x)))
      t).mul_const _

theorem laplaceMoment_contDiff (hX : ∀ j, Measurable (X j))
    {B : ℝ} (hB : 0 ≤ B) (hXB : ∀ j x, ‖X j x‖ ≤ B)
    (G : Ω → ℂ) (hG : Measurable G) (A : ℝ) (hGA : ∀ x, ‖G x‖ ≤ A) :
    ContDiff ℂ ((⊤ : ENat) : WithTop ENat) (laplaceMoment X μ G) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing G A with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t =>
      (laplaceMoment_hasFDerivAt X μ hX hB hXB hG hGA t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun t => (laplaceMoment_hasFDerivAt X μ hX hB hXB hG hGA t).differentiableAt,
      by simp, fun d => ?_⟩
    have h (t : J → ℂ) :
        fderiv ℂ (laplaceMoment X μ G) t d =
          ∑ j, laplaceMoment X μ (fun x => G x * X j x) t * d j := by
      rw [(laplaceMoment_hasFDerivAt X μ hX hB hXB hG hGA t).fderiv]
      simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
    simp_rw [h]
    apply ContDiff.sum
    intro j _
    refine (ih _ (hG.mul (hX j)) (A * B) fun x => ?_).mul contDiff_const
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hGA x) (hXB j x) (norm_nonneg _) ((norm_nonneg _).trans (hGA x))

end

end SigmaModel.Bg.Cumulants


