module

public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# GaussianDensity

Gaussian normalization at L1142 and the marginal density at L1509–1514.
Reference for the centered calculation: the formalization of the four-dimensional model,
`lean/Phi44/Proofs/S7/Entry/Gaussian.lean` (file licence unspecified in the checkout).
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder ENNReal

namespace SigmaModel.Bg

variable {ι : Type*} [Fintype ι]

private theorem standard_product_density :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      volume.withDensity (fun x : ι → ℝ => ENNReal.ofReal
        (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ *
          Real.exp (-(x ⬝ᵥ x) / 2))) := by
  let p := gaussianPDFReal 0 1
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have hprod (x : ι → ℝ) :
      ∏ i, p (x i) = ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ *
        Real.exp (-(x ⬝ᵥ x) / 2) := by
    have hp (z : ℝ) : p z = c * Real.exp (-(z * z) / 2) := by
      simp [p, c, gaussianPDFReal_def, pow_two, div_eq_mul_inv]
    simp_rw [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      dotProduct, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    dsimp [c]
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  simp_rw [← hprod]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i)),
    volume_pi, Measure.restrict_pi_pi]
  have hi : ∀ i, Integrable p ((volume : Measure ℝ).restrict (s i)) :=
    fun _ => (integrable_gaussianPDFReal 0 1).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f := fun _ => p) hi)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    funext i
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (gaussianPDFReal_nonneg 0 1))]
    rfl
  · exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 1)

private theorem map_density_equiv {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (e : E ≃ᵐ E) {p : E → ℝ≥0∞} (hp : Measurable p) :
    (μ.withDensity p).map e = (μ.map e).withDensity (p ∘ e.symm) := by
  ext s hs
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    setLIntegral_map hs (hp.comp e.symm.measurable) e.measurable]
  simp

theorem GaussianDensity.proof : GaussianDensity.Stmt := by
  intro ι _ _ m S hS
  let R := CFC.sqrt S
  have hR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRd : R.det = Real.sqrt S.det := by
    have h := congrArg Matrix.det hR
    rw [Matrix.det_mul, ← sq] at h
    rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).det_nonneg
  have hRp : 0 < R.det := hRd ▸ Real.sqrt_pos.2 hS.det_pos
  have hunit := isUnit_iff_ne_zero.mpr hRp.ne'
  have hRt : Rᵀ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq
  let e := (Matrix.toLinearEquiv' R
    (Matrix.invertibleOfIsUnitDet R hunit)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let shift := (Homeomorph.addLeft m).toMeasurableEquiv
  have he (x : ι → ℝ) : e x = R *ᵥ x := rfl
  have hei (x : ι → ℝ) : e.symm x = R⁻¹ *ᵥ x := by
    have h := congrArg (fun y => R⁻¹ *ᵥ y) (he (e.symm x))
    rwa [e.apply_symm_apply, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, eq_comm] at h
  have hc : gaussianCoords m S =
      ((Measure.pi (fun _ : ι => gaussianReal 0 1)).map e).map shift := by
    rw [gaussianCoords, multivariateGaussian, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map shift.measurable e.measurable]
    congr 1
  let p (x : ι → ℝ) := ENNReal.ofReal
    (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ * Real.exp (-(x ⬝ᵥ x) / 2))
  have hp : Measurable p := by unfold p dotProduct; fun_prop
  have hv : (volume : Measure (ι → ℝ)).map e = ENNReal.ofReal (R.det⁻¹) • volume := by
    change (volume : Measure (ι → ℝ)).map (Matrix.toLin' R) = _
    simpa only [abs_of_pos (inv_pos.mpr hRp)] using
      (Real.map_matrix_volume_pi_eq_smul_volume_pi hRp.ne')
  rw [hc, standard_product_density, map_density_equiv _ e hp,
    map_density_equiv _ shift (hp.comp e.symm.measurable), hv,
    Measure.map_smul (hf := shift.measurable.aemeasurable),
    show (volume : Measure (ι → ℝ)).map shift = volume from map_add_left_eq_self volume m,
    withDensity_smul_measure,
    ← withDensity_smul _ ((hp.comp e.symm.measurable).comp shift.symm.measurable)]
  congr 1
  funext x
  have hshift : shift.symm x = x - m := by
    change -m + x = x - m
    abel
  have hq (y : ι → ℝ) :
      e.symm y ⬝ᵥ e.symm y = y ⬝ᵥ (S⁻¹ *ᵥ y) := by
    rw [hei, ← dotProduct_transpose_mulVec, transpose_nonsing_inv, hRt,
      mulVec_mulVec, ← Matrix.mul_inv_rev, hR]
  change ENNReal.ofReal (R.det⁻¹) * p (e.symm (shift.symm x)) = _
  rw [hshift]
  dsimp [p]
  rw [hq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRp.le), hRd, mul_inv]
  congr 1
  ring

end SigmaModel.Bg

