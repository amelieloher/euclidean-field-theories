module

public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# GaussianExponentialMoment

The dimension bound at L1585–1589 and the trace bound at L3168 follow
from the product formula in an eigenbasis, including zero eigenvalues.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal RealInnerProductSpace

namespace SigmaModel.Bg

private theorem standard_quadratic_moment (b : ℝ) (hb : 0 < 1 - 2 * b) :
    Integrable (fun x : ℝ => Real.exp (b * x ^ 2)) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp (b * x ^ 2) ∂gaussianReal 0 1) =
        (Real.sqrt (1 - 2 * b))⁻¹ := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have hpdf (x : ℝ) :
      (gaussianPDF 0 1 x).toReal * Real.exp (b * x ^ 2) =
        c * Real.exp (-((1 - 2 * b) / 2) * x ^ 2) := by
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    norm_num only [NNReal.coe_one, sub_zero, mul_one]
    dsimp [c]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul, hpdf]
    exact (integrable_exp_neg_mul_sq (div_pos hb (by norm_num))).const_mul c
  · rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul, hpdf]
    rw [integral_const_mul, integral_gaussian]
    have he : Real.pi / ((1 - 2 * b) / 2) = (2 * Real.pi) / (1 - 2 * b) := by
      field_simp
    rw [he, Real.sqrt_div (by positivity)]
    dsimp [c]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi)]

private theorem quadratic_factor_le_exp {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) :
    (Real.sqrt (1 - y))⁻¹ ≤ Real.exp y := by
  have hp : 0 < 1 - y := by linarith
  have hs : 0 < (Real.sqrt (1 - y))⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 hp)
  have hi : (1 - y)⁻¹ - 1 ≤ 2 * y := by
    rw [inv_eq_one_div, div_sub_one hp.ne', div_le_iff₀ hp]
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')]
  have hl := (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans hi
  rw [Real.log_inv] at hl
  rw [← Real.exp_log hs, Real.exp_le_exp, Real.log_inv, Real.log_sqrt hp.le]
  linarith

private theorem sq_norm_eq_dot {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

private theorem spectral_gaussian_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∃ T : (ι → ℝ) → EuclideanSpace ℝ ι,
      MeasurePreserving T (Measure.pi (fun _ : ι => gaussianReal 0 1))
        (multivariateGaussian 0 S) ∧
      ∀ x, ‖T x‖ ^ 2 = ∑ i, hS.isHermitian.eigenvalues i * x i ^ 2 := by
  let h := hS.isHermitian
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let l := h.eigenvalues
  let D := Matrix.diagonal (fun i => Real.sqrt (l i))
  let L := (Matrix.toEuclideanLin (U * D)).toContinuousLinearMap
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  have hD : D * D = Matrix.diagonal l := by
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hS.eigenvalues_nonneg i)
  have hs : S = U * Matrix.diagonal l * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using h.spectral_theorem
  have hDD : U * D * 1 * (U * D)ᵀ = S := by
    rw [mul_one, transpose_mul, hDt, Matrix.mul_assoc, ← Matrix.mul_assoc D, hD,
      ← Matrix.mul_assoc, ← hs]
  have hu : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  refine ⟨L ∘ WithLp.toLp 2, ⟨L.continuous.measurable.comp (by fun_prop), ?_⟩, ?_⟩
  · rw [← Measure.map_map L.continuous.measurable (by fun_prop), map_pi_eq_stdGaussian,
      ← multivariateGaussian_zero_one]
    have he := GaussianAffineImage.proof (0 : EuclideanSpace ℝ ι) (0 : EuclideanSpace ℝ ι)
      1 (U * D) Matrix.PosSemidef.one
    simpa only [zero_add, map_zero, hDD] using he
  · intro x
    rw [sq_norm_eq_dot]
    change ((U * D) *ᵥ x) ⬝ᵥ ((U * D) *ᵥ x) = _
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec U, mulVec_mulVec, hu, one_mulVec]
    simp only [D, mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, mul_pow, Real.sq_sqrt (hS.eigenvalues_nonneg i)]

private theorem eigenvalue_le_of_quadratic_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ}
    (hK : ∀ x : ι → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ K * (x ⬝ᵥ x)) (i : ι) :
    hS.isHermitian.eigenvalues i ≤ K := by
  let h := hS.isHermitian
  let x := h.eigenvectorBasis i
  have hx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [← sq_norm_eq_dot, h.eigenvectorBasis.orthonormal.norm_eq_one, one_pow]
  have hi := hK x.ofLp
  rw [h.mulVec_eigenvectorBasis i, dotProduct_smul, hx, smul_eq_mul, mul_one, mul_one] at hi
  exact hi

theorem GaussianExponentialMoment.proof : GaussianExponentialMoment.Stmt := by
  intro ι _ _ S K a hS _ ha hsmall hK f ν
  let l := hS.isHermitian.eigenvalues
  let g (i : ι) (x : ℝ) := Real.exp ((a * l i) * x ^ 2)
  have hnonneg (i : ι) : 0 ≤ 2 * a * l i :=
    mul_nonneg (mul_nonneg (by norm_num) ha) (hS.eigenvalues_nonneg i)
  have hhalf (i : ι) : 2 * a * l i ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (eigenvalue_le_of_quadratic_le hS hK i)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha)
    linarith
  have hi (i : ι) := standard_quadratic_moment (a * l i)
    (show 0 < 1 - 2 * (a * l i) by linarith [hhalf i])
  obtain ⟨T, hT, hnorm⟩ := spectral_gaussian_map hS
  have hfg : f ∘ T = fun x => ∏ i, g i (x i) := by
    funext x
    change Real.exp (a * ‖T x‖ ^ 2) = _
    rw [hnorm, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by simp only [g, l, mul_assoc]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Integrable (f ∘ T) (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
    rw [hfg]
    exact Integrable.fintype_prod (f := g) fun i => (hi i).1
  refine ⟨(hT.integrable_comp hf.aestronglyMeasurable).mp hg, ?_⟩
  have he : (∫ x, f x ∂ν) = ∏ i, (Real.sqrt (1 - 2 * a * l i))⁻¹ := by
    change (∫ x, f x ∂multivariateGaussian 0 S) = _
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable]
    change (∫ x, (f ∘ T) x ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) = _
    rw [hfg, integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun i _ => by simpa only [g, mul_assoc] using (hi i).2
  rw [he]
  constructor
  · calc
      ∏ i, (Real.sqrt (1 - 2 * a * l i))⁻¹ ≤ ∏ _ : ι, Real.sqrt 2 := by
        refine Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) fun i _ => ?_
        have hs : (1 / 2 : ℝ) ≤ 1 - 2 * a * l i := by linarith [hhalf i]
        calc
          (Real.sqrt (1 - 2 * a * l i))⁻¹ ≤ (Real.sqrt (1 / 2))⁻¹ :=
            (inv_le_inv₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by norm_num))).2
              (Real.sqrt_le_sqrt hs)
          _ = Real.sqrt 2 := by rw [one_div, Real.sqrt_inv, inv_inv]
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        congr 1
        ring
  · calc
      ∏ i, (Real.sqrt (1 - 2 * a * l i))⁻¹ ≤ ∏ i, Real.exp (2 * a * l i) :=
        Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
          (fun i _ => quadratic_factor_le_exp (hnonneg i) (hhalf i))
      _ = Real.exp (2 * a * S.trace) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, hS.isHermitian.trace_eq_sum_eigenvalues]
        rfl

end SigmaModel.Bg
