module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import SigmaModel.Proofs.Bg.Paths.Completion.Conditional
public import SigmaModel.Proofs.Bg.Paths.Completion.Taylor

/-!
# Gaussian correction for GaussCompletion

The independent Gaussian contribution to the discrete coupling at L8224–L8236.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator ProbabilityTheory

namespace SigmaModel.Bg.GaussCompletion

/-- A centered Gaussian with covariance given by its matrix argument. -/
noncomputable def normalNoise {d : ℕ} (C : Cov d) (z : Amb d) : Amb d :=
  applyCov (CFC.sqrt C) z

@[fun_prop] lemma measurable_normalNoise {d : ℕ} :
    Measurable (fun p : Cov d × Amb d => normalNoise p.1 p.2) := by
  exact measurable_applyCov (sqrt_cov_measurable.comp measurable_fst) measurable_snd

lemma normalNoise_map {d : ℕ} (x : Amb d) (C : Cov d) :
    (stdGaussian (Amb d)).map (fun z => x + normalNoise C z) = multivariateGaussian x C := by
  rw [multivariateGaussian]
  rfl

lemma integral_normalNoise_char {d : ℕ} (x ξ : Amb d) {C : Cov d} (hC : C.PosSemidef) :
    (∫ z, Complex.exp (Complex.I * (inner ℝ ξ (x + normalNoise C z) : ℂ))
        ∂stdGaussian (Amb d)) =
      dampedChar (inner ℝ ξ x) (inner ℝ ξ (applyCov C ξ)) := by
  have he : Measurable (fun y : Amb d => Complex.exp (Complex.I * (inner ℝ ξ y : ℂ))) := by
    fun_prop
  have hm : Measurable (fun z : Amb d => x + normalNoise C z) := by fun_prop
  rw [← integral_map hm.aemeasurable he.aestronglyMeasurable, normalNoise_map]
  rw [show (∫ y, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) ∂multivariateGaussian x C) =
      charFun (multivariateGaussian x C) ξ by
        rw [charFun_apply]
        simp only [real_inner_comm ξ, mul_comm]]
  rw [charFun_multivariateGaussian hC, dampedChar, gaussianChar, ← Complex.exp_add,
    Matrix.inner_toEuclideanCLM]
  congr 1
  push_cast
  ring

private lemma gaussian_coordinate_integral_sq {d : ℕ} (x : Amb d) {C : Cov d}
    (hC : C.PosSemidef) (i : Fin d) :
    (∫ y, y i ^ 2 ∂multivariateGaussian x C) = C i i + (x i) ^ 2 := by
  let μ := multivariateGaussian x C
  have hmean : (∫ y, y i ∂μ) = x i := by
    let L : Amb d →L[ℝ] ℝ := EuclideanSpace.proj i
    change (∫ y, L y ∂μ) = x i
    have hc := L.integral_comp_comm (IsGaussian.integrable_id (μ := μ))
    simp only [id_eq, μ, integral_id_multivariateGaussian] at hc
    exact hc
  have hp : MemLp (fun y : Amb d => y i) 2 μ :=
    coordinate_memLp (IsGaussian.memLp_two_id (μ := μ)) i
  have hvar := variance_eval_multivariateGaussian (μ := x) hC i
  change variance (fun y : Amb d => y i) μ = C i i at hvar
  rw [variance_eq_sub hp, hmean] at hvar
  change (∫ y, y i ^ 2 ∂μ) - (x i) ^ 2 = C i i at hvar
  exact (sub_eq_iff_eq_add.mp hvar)

lemma gaussian_integral_norm_sq {d : ℕ} (x : Amb d) {C : Cov d} (hC : C.PosSemidef) :
    (∫ y, ‖y‖ ^ 2 ∂multivariateGaussian x C) = ‖x‖ ^ 2 + C.trace := by
  have hI (i : Fin d) :
      Integrable (fun y : Amb d => y i ^ 2) (multivariateGaussian x C) := by
    have h : MemLp (fun y : Amb d => y i) 2 (multivariateGaussian x C) :=
      coordinate_memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian x C)) i
    exact h.integrable_sq
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ (fun i _ => hI i)]
  simp only [gaussian_coordinate_integral_sq x hC, Finset.sum_add_distrib, Matrix.trace,
    Matrix.diag, add_comm]

lemma lintegral_normalNoise_sq {d : ℕ} (x : Amb d) {C : Cov d} (hC : C.PosSemidef) :
    (∫⁻ z, ‖x - normalNoise C z‖ₑ ^ 2 ∂stdGaussian (Amb d)) =
      ENNReal.ofReal (‖x‖ ^ 2 + C.trace) := by
  have hm : Measurable (fun z : Amb d => -x + normalNoise C z) := by fun_prop
  have he (z : Amb d) : ‖x - normalNoise C z‖ₑ = ‖-x + normalNoise C z‖ₑ := by
    rw [← enorm_neg (x - normalNoise C z)]
    congr 1
    abel
  simp_rw [he]
  rw [← lintegral_map (show Measurable (fun y : Amb d => ‖y‖ₑ ^ 2) by fun_prop) hm,
    normalNoise_map]
  have he' (y : Amb d) : ‖y‖ₑ ^ 2 = ENNReal.ofReal (‖y‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [he']
  have hLp : MemLp id 2 (multivariateGaussian (-x) C) := IsGaussian.memLp_two_id
  have hInt : Integrable (fun y => ‖y‖ ^ 2) (multivariateGaussian (-x) C) :=
    hLp.integrable_norm_pow' (p := 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _),
    gaussian_integral_norm_sq (-x) hC, norm_neg]

end SigmaModel.Bg.GaussCompletion
