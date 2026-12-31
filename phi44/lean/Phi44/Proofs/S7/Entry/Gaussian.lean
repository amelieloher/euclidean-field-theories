module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! Lebesgue density of the finite-dimensional Gaussian in paper lines 910–914. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix MatrixOrder

namespace Phi44.Proofs.Entry

private theorem pi_withDensity_real {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hi : ∀ i, Integrable (f i)) (hp : ∀ i z, 0 ≤ f i z) :
    Measure.pi (fun i => volume.withDensity (fun z => ENNReal.ofReal (f i z))) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  let μ (i : ι) := (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (f i z))
  have (i : ι) : IsFiniteMeasure (μ i) := ⟨by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi i) (Filter.Eventually.of_forall (hp i))]
    exact ENNReal.ofReal_lt_top⟩
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  have hi' : Integrable (fun x : ι → ℝ => ∏ i, f i (x i))
      (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) :=
    Integrable.fintype_prod (f := f) fun i => (hi i).restrict
  have he : (volume : Measure (ι → ℝ)).restrict (Set.pi Set.univ s) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (s i)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hp i (x i)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [withDensity_apply _ (hs i),
      ← ofReal_integral_eq_lintegral_ofReal (hi i).restrict (Filter.Eventually.of_forall (hp i))]
  · exact fun i _ => integral_nonneg (hp i)

private theorem stdGaussian_pi_density (ι : Type*) [Fintype ι] :
    ∃ c : ℝ, 0 < c ∧
      Measure.pi (fun _ : ι => gaussianReal 0 1) =
        (volume : Measure (ι → ℝ)).withDensity (fun x =>
          ENNReal.ofReal (c * Real.exp (-(x ⬝ᵥ x) / 2))) := by
  let a := (√(2 * Real.pi))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨a ^ Fintype.card ι, pow_pos ha _, ?_⟩
  have hg : (fun _ : ι => gaussianReal 0 1) =
      fun _ => volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    funext fun _ => gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hg]
  rw [pi_withDensity_real _ (fun _ => integrable_gaussianPDFReal _ _)
    (fun _ => gaussianPDFReal_nonneg _ _)]
  congr 1
  funext x
  congr 1
  have he (z : ℝ) : gaussianPDFReal 0 1 z = a * Real.exp (-(z ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    norm_num [a, mul_comm, div_eq_mul_inv]
  simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    dotProduct, ← Finset.sum_div, ← Finset.sum_neg_distrib, pow_two]

private theorem sqrt_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) :
    (multivariateGaussian 0 C).map WithLp.ofLp =
      (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun x => CFC.sqrt C *ᵥ x) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, zero_add, ofLp_toEuclideanCLM]

public theorem gaussian_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (multivariateGaussian 0 C).map WithLp.ofLp =
      (volume : Measure (ι → ℝ)).withDensity (fun x =>
        ENNReal.ofReal (c * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2))) := by
  obtain ⟨c, hc, hstd⟩ := stdGaussian_pi_density ι
  let S := CFC.sqrt C
  have hSsq : S * S = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hSdet : S.det ≠ 0 := by
    intro hd
    have hh := congrArg Matrix.det hSsq
    rw [Matrix.det_mul, hd, zero_mul] at hh
    exact hC.det_pos.ne' hh.symm
  have hSunit := isUnit_iff_ne_zero.mpr hSdet
  have hSH : Sᵀ = S := by
    have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
    exact Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
  have hi : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSH]
  have hiC : S⁻¹ * S⁻¹ = C⁻¹ := by
    rw [← hSsq, Matrix.mul_inv_rev]
  let invertibleS := Matrix.invertibleOfIsUnitDet S hSunit
  let e := (Matrix.toLinearEquiv' S invertibleS).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he (x : ι → ℝ) : e x = S *ᵥ x := rfl
  have hei (x : ι → ℝ) : e.symm x = S⁻¹ *ᵥ x := by
    have hh := he (e.symm x)
    rw [e.apply_symm_apply] at hh
    have hh' := congrArg (fun y => S⁻¹ *ᵥ y) hh
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSunit, Matrix.one_mulVec] at hh'
    exact hh'.symm
  have hvol : (volume : Measure (ι → ℝ)).map e = ENNReal.ofReal |S.det⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hSdet
  refine ⟨|S.det⁻¹| * c, mul_pos (abs_pos.mpr (inv_ne_zero hSdet)) hc, ?_⟩
  rw [sqrt_map_pi, hstd, show (fun x => CFC.sqrt C *ᵥ x) = e from funext fun x => (he x).symm]
  ext s hs
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  let f (x : ι → ℝ) := ENNReal.ofReal (c * Real.exp (-(e.symm x ⬝ᵥ e.symm x) / 2))
  have hf : Measurable f := by
    have hm : Measurable (fun x : ι → ℝ => ENNReal.ofReal (c * Real.exp (-(x ⬝ᵥ x) / 2))) := by
      unfold dotProduct
      fun_prop
    exact hm.comp e.symm.measurable
  have hh : (fun x => ENNReal.ofReal (c * Real.exp (-(x ⬝ᵥ x) / 2))) = f ∘ e := by
    funext x
    simp only [f, Function.comp_apply, e.symm_apply_apply]
  rw [hh]
  change (∫⁻ x in e ⁻¹' s, f (e x) ∂volume) = _
  rw [← setLIntegral_map (μ := volume) hs hf e.measurable, hvol, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  unfold f
  rw [hei, ← Matrix.dotProduct_transpose_mulVec, hi, Matrix.mulVec_mulVec, hiC,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

end Phi44.Proofs.Entry
