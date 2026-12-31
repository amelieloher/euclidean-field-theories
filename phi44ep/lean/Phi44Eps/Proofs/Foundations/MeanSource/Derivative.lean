module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
public import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.Field.Derivatives
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The derivative in the source of the mean of a function of the spins

Paper `paper/phi44eps.tex`, lines 8130 and 8144. The target is `meanSourceDerivative`.

With `N_F(h) = ∫ F exp(ferroExponent J h)` under the product of the single-spin measures, the mean of `F` is `N_F(h) / N_1(h)`. The integral `N_F` is differentiated
under the integral sign, and its derivative is `∑ₓ N_{φ(x) F}(h) dh(x)`. The coefficients are integrals of the same kind, hence differentiable, hence continuous. So
`N_F` is of class `C¹`. The value of the derivative is the covariance of `hasDerivAt_integral_field`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace MeanSource

variable {X : Type*} [Fintype X]

/-- Polynomial growth implies exponential growth. -/
theorem expBounded_of_hasPolyGrowth {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) : ExpBounded F := by
  obtain ⟨C, p, hC⟩ := hF
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C + p, fun φ => (hC φ).trans ?_⟩
  have hS : 0 ≤ ∑ x, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have h1 : ‖φ‖ ≤ ∑ x, |φ x| := (pi_norm_le_iff_of_nonneg hS).mpr fun x =>
    Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have h2 : (1 + ‖φ‖) ^ p ≤ Real.exp ((C + p) * ∑ x, |φ x|) := by
    calc (1 + ‖φ‖) ^ p ≤ Real.exp (∑ x, |φ x|) ^ p := by
          gcongr
          linarith [Real.add_one_le_exp (∑ x, |φ x|)]
      _ = Real.exp (p * ∑ x, |φ x|) := (Real.exp_nat_mul _ p).symm
      _ ≤ Real.exp ((C + p) * ∑ x, |φ x|) := by
          gcongr
          linarith
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)

private theorem expBounded_apply (x : X) : ExpBounded fun φ : X → ℝ => φ x := by
  refine ⟨1, fun φ => ?_⟩
  have h1 : |φ x| ≤ ∑ y, |φ y| := Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  linarith [Real.add_one_le_exp (1 * ∑ y, |φ y|)]

/-- The linear form `f ↦ ∑ₓ φ(x) f(x)`. -/
private noncomputable def pairing (φ : X → ℝ) : (X → ℝ) →L[ℝ] ℝ := ∑ x, φ x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x

private theorem pairing_apply (φ f : X → ℝ) : pairing φ f = ∑ x, φ x * f x := by
  simp [pairing]

private theorem norm_pairing_le (φ : X → ℝ) : ‖pairing φ‖ ≤ quadWeight φ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (quadWeight_nonneg φ) fun f => ?_
  rw [pairing_apply]
  calc ‖∑ x, φ x * f x‖ ≤ ∑ x, |φ x| * ‖f‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f x) (abs_nonneg _)
    _ ≤ quadWeight φ * ‖f‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_abs_le_quadWeight φ) (norm_nonneg _)

private theorem continuous_pairing : Continuous (pairing : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ) := by
  unfold pairing
  fun_prop

private theorem hasFDerivAt_ferroExponent (J : Matrix X X ℝ) (h φ : X → ℝ) :
    HasFDerivAt (fun h => ferroExponent J h φ) (pairing φ) h := by
  have e : (fun h => ferroExponent J h φ) = fun h => (∑ x, ∑ y, J x y * φ x * φ y) / 2 + pairing φ h := by
    funext h
    simp only [ferroExponent, pairing_apply, mul_comm (φ _)]
  rw [e]
  exact (pairing φ).hasFDerivAt.const_add _

/-- Near a source `h₀` all exponents have a common quadratic bound. -/
private theorem ferroExponent_le_of_mem_ball (J : Matrix X X ℝ) {h₀ h : X → ℝ} (hh : h ∈ Metric.ball h₀ 1) (φ : X → ℝ) :
    ferroExponent J h φ ≤ ((∑ x, ∑ y, |J x y|) + ∑ x, (|h₀ x| + 1)) * quadWeight φ := by
  refine ((le_abs_self _).trans (abs_ferroExponent_le J h φ)).trans (mul_le_mul_of_nonneg_right ?_ (quadWeight_nonneg φ))
  refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
  have h1 : |h x - h₀ x| ≤ 1 := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist h h₀ x).trans (Metric.mem_ball.mp hh).le
  have h2 := abs_sub_abs_le_abs_sub (h x) (h₀ x)
  linarith

/-- Differentiation in the source under the integral sign. -/
private theorem hasFDerivAt_integral {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) {F : (X → ℝ) → ℝ} (hF : Continuous F)
    (hb : ExpBounded F) (h₀ : X → ℝ) :
    HasFDerivAt (fun h => ∫ φ, F φ * Real.exp (ferroExponent J h φ) ∂ferroRef g b X)
      (∑ x, (∫ φ, F φ * φ x * Real.exp (ferroExponent J h₀ φ) ∂ferroRef g b X) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) h₀ := by
  obtain ⟨C, hC0, hC⟩ := expBounded_le_quadWeight hb
  set M : ℝ := (∑ x, ∑ y, |J x y|) + ∑ x, (|h₀ x| + 1) with hM
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := ferroRef g b X) (x₀ := h₀) (s := Metric.ball h₀ 1)
    (F := fun h φ => F φ * Real.exp (ferroExponent J h φ))
    (F' := fun h φ => (F φ * Real.exp (ferroExponent J h φ)) • pairing φ)
    (bound := fun φ => C * Real.exp ((C + M + 1) * quadWeight φ)) (Metric.ball_mem_nhds h₀ one_pos)
    (Filter.Eventually.of_forall fun h => (hF.mul (continuous_ferroExponent J h).rexp).aestronglyMeasurable)
    (integrable_mul_exp_ferroExponent hg b J h₀ hF hb)
    ((hF.mul (continuous_ferroExponent J h₀).rexp).smul continuous_pairing).aestronglyMeasurable
    (ae_of_all _ fun φ h hh => ?_) ((integrable_exp_quadWeight hg b _).const_mul C) (ae_of_all _ fun φ h _ => ?_)
  · refine key.congr_fderiv ?_
    have hint : ∀ x, Integrable (fun φ : X → ℝ => (F φ * φ x * Real.exp (ferroExponent J h₀ φ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) (ferroRef g b X) := fun x =>
      (integrable_mul_exp_ferroExponent hg b J h₀ (hF.mul (continuous_apply x)) (expBounded_mul hb (expBounded_apply x))).smul_const _
    calc ∫ φ, (F φ * Real.exp (ferroExponent J h₀ φ)) • pairing φ ∂ferroRef g b X
        = ∫ φ, ∑ x, (F φ * φ x * Real.exp (ferroExponent J h₀ φ)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x ∂ferroRef g b X := by
          refine integral_congr_ae (ae_of_all _ fun φ => ?_)
          simp only [pairing, Finset.smul_sum, smul_smul, mul_right_comm]
      _ = _ := by
          rw [integral_finsetSum _ fun x _ => hint x]
          exact Finset.sum_congr rfl fun x _ => integral_smul_const _ _
  · have hQ := quadWeight_nonneg φ
    have hQe : ‖pairing φ‖ ≤ Real.exp (quadWeight φ) :=
      (norm_pairing_le φ).trans (by linarith [Real.add_one_le_exp (quadWeight φ)])
    rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    calc |F φ| * Real.exp (ferroExponent J h φ) * ‖pairing φ‖
        ≤ C * Real.exp (C * quadWeight φ) * Real.exp (M * quadWeight φ) * Real.exp (quadWeight φ) := by
          have h1 := hC φ
          have h2 := ferroExponent_le_of_mem_ball J hh φ
          gcongr
      _ = C * Real.exp ((C + M + 1) * quadWeight φ) := by
          have e : (C + M + 1) * quadWeight φ = C * quadWeight φ + M * quadWeight φ + quadWeight φ := by ring
          rw [e, Real.exp_add, Real.exp_add]
          ring
  · refine ((hasFDerivAt_ferroExponent J h φ).exp.const_mul (F φ)).congr_fderiv ?_
    rw [smul_smul]

/-- The integral `∫ F exp(ferroExponent J h)` is of class `C¹` in the source `h`. -/
theorem contDiff_integral_mul_exp {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) {F : (X → ℝ) → ℝ} (hF : Continuous F)
    (hb : ExpBounded F) : ContDiff ℝ 1 fun h => ∫ φ, F φ * Real.exp (ferroExponent J h φ) ∂ferroRef g b X := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, ?_, hasFDerivAt_integral hg b J hF hb⟩
  refine continuous_finsetSum _ fun x _ => Continuous.fun_smul ?_ continuous_const
  exact continuous_iff_continuousAt.mpr fun h =>
    (hasFDerivAt_integral hg b J (hF.mul (continuous_apply x)) (expBounded_mul hb (expBounded_apply x)) h).continuousAt

end MeanSource

/-- **The derivative in the source of the mean of a function of the spins** (lines 8130 and 8144). -/
theorem meanSourceDerivative : Phi44Eps.MeanSourceDerivative.Stmt := by
  intro X _ _ g b J hgb _ F hF hFp
  have hg := hgb.1
  have hb := MeanSource.expBounded_of_hasPolyGrowth hFp
  have hC1 : ContDiff ℝ 1 fun h => ∫ φ, F φ ∂ferroLaw g b J h := by
    have h1 := MeanSource.contDiff_integral_mul_exp hg b J (F := fun _ => 1) continuous_const (expBounded_const 1)
    simp only [one_mul] at h1
    simp_rw [integral_ferroLaw hg]
    exact (MeanSource.contDiff_integral_mul_exp hg b J hF hb).div h1 fun h => (integral_exp_ferroExponent_pos hg b J h).ne'
  refine ⟨hC1, fun h => ⟨integrable_ferroLaw hg b J h hF hb, fun x => ?_⟩⟩
  have hd : DifferentiableAt ℝ (fun h => ∫ φ, F φ ∂ferroLaw g b J h) h := (hC1.differentiable one_ne_zero) h
  have hl : linearSum Finset.univ (Pi.single x (1 : ℝ)) = fun φ : X → ℝ => φ x := by
    funext φ
    simp [linearSum, Pi.single_apply]
  have h2 := hasDerivAt_integral_field hgb J h (Pi.single x 1) hF hb
  rw [hl] at h2
  rw [spinGradient, ← hd.lineDeriv_eq_fderiv, covariance_comm]
  exact h2.deriv

end Phi44Eps.Proofs
