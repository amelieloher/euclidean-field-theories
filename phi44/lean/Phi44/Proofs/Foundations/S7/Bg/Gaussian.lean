module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Lebesgue density for the nonsingular Gaussian noise of paper line 910. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix MatrixOrder

namespace Phi44.Proofs

private theorem finite_density_product {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    (hi : Integrable f) (hn : ∀ t, 0 ≤ f t)
    [IsFiniteMeasure ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (f t)))] :
    Measure.pi (fun _ : ι => (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (f t))) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, f (x i))) := by
  apply Measure.pi_eq
  intro t ht
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), volume_pi, Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ => f) (fun _ => hi.restrict))
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => hn _)]
  rw [integral_fintype_prod_eq_prod (fun _ => f), ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [withDensity_apply _ (ht i), ← ofReal_integral_eq_lintegral_ofReal hi.restrict
      (Filter.Eventually.of_forall hn)]
  · exact fun _ _ => integral_nonneg hn

private theorem standard_density (ι : Type*) [Fintype ι] :
    ∃ c : ℝ, 0 < c ∧ Measure.pi (fun _ : ι => gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (c * Real.exp (-(x ⬝ᵥ x) / 2))) := by
  let a := (√(2 * Real.pi))⁻¹
  refine ⟨a ^ Fintype.card ι, pow_pos (by dsimp [a]; positivity) _, ?_⟩
  have h : gaussianReal 0 1 = volume.withDensity (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have : IsFiniteMeasure ((volume : Measure ℝ).withDensity
      (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t))) := h ▸ inferInstanceAs (IsFiniteMeasure (gaussianReal 0 1))
  simp_rw [h]
  rw [finite_density_product (gaussianPDFReal 0 1) (integrable_gaussianPDFReal _ _)
    (gaussianPDFReal_nonneg _ _)]
  have he (z : ℝ) : gaussianPDFReal 0 1 z = a * Real.exp (-(z ^ 2) / 2) := by
    simp [gaussianPDFReal, a]
  congr 1
  funext x
  simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    dotProduct, ← Finset.sum_div, ← Finset.sum_neg_distrib, pow_two]

public theorem firstNoise_gaussian_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (multivariateGaussian 0 C).map WithLp.ofLp =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (c * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2))) := by
  let S := CFC.sqrt C
  have hSS : S * S = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hd : S.det ≠ 0 := by
    have hc := hC.det_pos
    rw [← hSS, Matrix.det_mul] at hc
    exact fun h => by rw [h, zero_mul] at hc; exact (lt_irrefl _ hc)
  let e := (Matrix.toLinearEquiv' S (Matrix.invertibleOfIsUnitDet S
    (isUnit_iff_ne_zero.mpr hd))).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he (x : ι → ℝ) : e x = S *ᵥ x := rfl
  have hei (x : ι → ℝ) : e.symm x = S⁻¹ *ᵥ x := by
    -- Apply the nonsingular inverse to the equality defining the square-root map.
    have h := congrArg (fun y => S⁻¹ *ᵥ y) ((he (e.symm x)).symm.trans (e.apply_symm_apply x))
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec] at h
    exact h
  have hsym : Sᵀ = S := isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have hq (x : ι → ℝ) : e.symm x ⬝ᵥ e.symm x = x ⬝ᵥ (C⁻¹ *ᵥ x) := by
    rw [hei, ← dotProduct_transpose_mulVec, transpose_nonsing_inv, hsym, mulVec_mulVec,
      ← Matrix.mul_inv_rev, hSS]
  have hmap : (multivariateGaussian 0 C).map WithLp.ofLp =
      (Measure.pi (fun _ : ι => gaussianReal 0 1)).map e := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply, zero_add, ofLp_toEuclideanCLM, he, S]
  obtain ⟨a, ha, hstd⟩ := standard_density ι
  refine ⟨|S.det⁻¹| * a, mul_pos (abs_pos.mpr (inv_ne_zero hd)) ha, ?_⟩
  rw [hmap, hstd]
  let f (x : ι → ℝ) := ENNReal.ofReal (a * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2))
  have hf : Measurable f := by unfold f dotProduct mulVec; fun_prop
  have hfe (x : ι → ℝ) : f (e x) = ENNReal.ofReal (a * Real.exp (-(x ⬝ᵥ x) / 2)) := by
    simp only [f, ← hq, e.symm_apply_apply]
  have hvol : (volume : Measure (ι → ℝ)).map e = ENNReal.ofReal |S.det⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hd
  ext t ht
  rw [e.map_apply, withDensity_apply _ (e.measurable ht), withDensity_apply _ ht]
  simp_rw [← hfe]
  rw [← setLIntegral_map (μ := volume) ht hf e.measurable, hvol, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

end Phi44.Proofs
