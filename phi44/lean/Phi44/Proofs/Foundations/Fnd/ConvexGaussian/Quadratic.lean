module

public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Density
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Gibbs laws of positive definite quadratics

Completing the square gives the Gaussian laws used at paper lines 608, 1460 and 1894.
-/

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal Matrix MatrixOrder

namespace Phi44.Proofs

public theorem gibbsLawQuadratic : GibbsLaw.quadratic.Stmt := by
  intro X _ _ A g hA
  let m := A⁻¹ *ᵥ g
  let S := CFC.sqrt A⁻¹
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card X
  have hSsq : S * S = A⁻¹ := CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg
  have hSA : S.det ≠ 0 := by
    have hn := hA.inv.det_pos.ne'
    rw [← hSsq, det_mul, mul_ne_zero_iff] at hn
    exact hn.1
  let hSU := (isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hSA)
  let L := S.toLinearEquiv' hSU.invertible
  let e : (X → ℝ) ≃ᵐ (X → ℝ) :=
    L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft m)
  have he (x : X → ℝ) : e x = m + S *ᵥ x := rfl
  have heinv (x : X → ℝ) : e.symm x = S⁻¹ *ᵥ (x - m) := by
    apply e.injective
    rw [e.apply_symm_apply, he, mulVec_mulVec, mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSA),
      one_mulVec]
    abel
  have hmap : (volume : Measure (X → ℝ)).map e = ENNReal.ofReal |S.det⁻¹| • volume := by
    change (volume : Measure (X → ℝ)).map (MeasurableEquiv.addLeft m ∘ Matrix.toLin' S) = _
    rw [← Measure.map_map (MeasurableEquiv.addLeft m).measurable (LinearMap.continuous_of_finiteDimensional _).measurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hSA,
      Measure.map_smul _ (MeasurableEquiv.addLeft m).measurable.aemeasurable,
      show Measure.map (MeasurableEquiv.addLeft m) volume = volume from
        (measurePreserving_add_left (volume : Measure (X → ℝ)) m).map_eq]
  have hs : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg A⁻¹).posSemidef.isHermitian.eq
  have hSinvSq : S⁻¹ * S⁻¹ = A := by
    rw [← Matrix.mul_inv_rev, hSsq, nonsing_inv_nonsing_inv A
      ((isUnit_iff_isUnit_det A).mp hA.isUnit)]
  have hform (x : X → ℝ) : (∑ i, (e.symm x i) ^ 2) = (x - m) ⬝ᵥ (A *ᵥ (x - m)) := by
    rw [heinv, ← hSinvSq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_nonsing_inv, hs]
    simp only [dotProduct, sq]
  have hAg : A *ᵥ m = g := by
    rw [show m = A⁻¹ *ᵥ g from rfl, mulVec_mulVec,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hSym : A.IsSymm := by
    exact (conjTranspose_eq_transpose_of_trivial A).symm.trans hA.isHermitian.eq
  let W : (X → ℝ) → ℝ := fun x => 1 / 2 * (x ⬝ᵥ (A *ᵥ x)) - g ⬝ᵥ x
  have hcomplete (x : X → ℝ) :
      -(1 / 2) * (∑ i, (e.symm x i) ^ 2) = -(1 / 2) * (m ⬝ᵥ g) + -W x := by
    have hcross : m ⬝ᵥ (A *ᵥ x) = g ⬝ᵥ x := by
      rw [hSym.dotProduct_mulVec_comm, hAg, dotProduct_comm]
    rw [hform]
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hAg, hcross, dotProduct_comm x g, W]
    ring
  let μ := (multivariateGaussian (toLp 2 m) A⁻¹).map ofLp
  have hμ : μ = (stdGaussianField X).map e := by
    dsimp [μ]
    rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    rw [← map_pi_eq_stdGaussian, ← stdGaussianField, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  have : IsProbabilityMeasure μ := ⟨by rw [hμ, Measure.map_apply e.measurable MeasurableSet.univ]; simp⟩
  let k := |S.det⁻¹| * c * Real.exp (-(1 / 2) * (m ⬝ᵥ g))
  have hk : 0 < k := by
    dsimp [k, c]
    exact mul_pos (mul_pos (abs_pos.mpr (inv_ne_zero hSA)) (by positivity)) (Real.exp_pos _)
  have hdensity : μ = volume.withDensity (fun x => ENNReal.ofReal (k * Real.exp (-W x))) := by
    rw [hμ, stdGaussianField_withDensity, map_withDensity_equiv, hmap, withDensity_smul_measure,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    change ENNReal.ofReal |S.det⁻¹| *
      ENNReal.ofReal (c * Real.exp (-(1 / 2) * ∑ i, e.symm x i ^ 2)) =
        ENNReal.ofReal (k * Real.exp (-W x))
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hcomplete, Real.exp_add]
    simp only [k, mul_assoc]
  have hW : Measurable W := by
    unfold W dotProduct mulVec
    fun_prop
  exact gibbsLaw_of_probability_density W hW k hk μ hdensity

end Phi44.Proofs
