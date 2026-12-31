module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.S1112.Bounds.Cosine
public import Phi44Eps.Proofs.S1112.Bounds.JumpWeights
import Phi44Eps.Proofs.S10.Calculus.Signed

/-!
# Quadratic cosine estimate and dilation of spatial weights

Paper lines 4494–4499. The squared-frequency bound follows from total
mass zero and the second moment. Dilation transforms the two weights
with degrees `2` and `-2`.
-/

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.Bounds

public theorem signedFourier_square_bound (μ : SignedMeasure Space) (hz : μ univ = 0) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∫⁻ x, squareWeight x ∂μ.variation ≤ ENNReal.ofReal K) (q : Space) : |signedFourier μ q| ≤ K * ‖q‖ ^ 2 := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have hc : Integrable (fun x : Space => Real.cos ⟪q, x⟫) μ.variation := .of_bound (by fun_prop) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have he : signedFourier μ q = ∫ᵛ x, (Real.cos ⟪q, x⟫ - 1) ∂•μ := by
    rw [VectorMeasure.integral_fun_sub hc (integrable_const 1), VectorMeasure.integral_const, hz]
    simp [signedFourier]
  have hh : ‖signedFourier μ q‖ₑ ≤ ENNReal.ofReal (K * ‖q‖ ^ 2) := by
    rw [he]
    refine (KernelNorm.enorm_integral_le μ _).trans ?_
    have hb (x : Space) : ‖Real.cos ⟪q, x⟫ - 1‖ₑ ≤ ENNReal.ofReal (‖q‖ ^ 2) * squareWeight x := by
      rw [← ofReal_norm, Real.norm_eq_abs, squareWeight, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine (abs_cos_sub_one_le_sq _).trans ?_
      have hi := abs_real_inner_le_norm q x
      rw [← sq_abs ⟪q, x⟫, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    refine (lintegral_mono hb).trans ?_
    rw [lintegral_const_mul _ squareWeight_measurable, ENNReal.ofReal_mul hK, mul_comm (ENNReal.ofReal K)]
    exact mul_le_mul' le_rfl hm
  rw [← ofReal_norm, Real.norm_eq_abs] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

private theorem signed_homogeneous_dilate (μ : SignedMeasure Space) {r : ℝ} (hr : 0 < r) (a d : ℝ)
    (w : Space → ℝ≥0∞) (hw : Measurable w) (hhom : ∀ x, w (r • x) = ENNReal.ofReal (r ^ d) * w x) :
    ∫⁻ x, w x ∂(r ^ a • μ.map (fun x => r • x)).variation = ENNReal.ofReal (r ^ (a + d)) * ∫⁻ x, w x ∂μ.variation := by
  have he : MeasurableEmbedding (fun x : Space => r • x) := (MeasurableEquiv.smul₀ r hr.ne').measurableEmbedding
  rw [VectorMeasure.variation_smul, ← Measure.coe_nnreal_smul, ← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), he.variation_map, lintegral_smul_measure, smul_eq_mul, lintegral_map hw he.measurable]
  simp_rw [hhom]
  rw [lintegral_const_mul _ hw, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]

public theorem signed_square_dilate (μ : SignedMeasure Space) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∫⁻ x, squareWeight x ∂(r ^ a • μ.map (fun x => r • x)).variation = ENNReal.ofReal (r ^ (a + 2)) * ∫⁻ x, squareWeight x ∂μ.variation := by
  refine signed_homogeneous_dilate μ hr a 2 _ squareWeight_measurable fun x => ?_
  rw [squareWeight, squareWeight, enorm_smul, mul_pow, Real.enorm_eq_ofReal hr.le, Real.rpow_two, ENNReal.ofReal_pow hr.le]

public theorem signed_inverse_dilate (μ : SignedMeasure Space) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∫⁻ x, inverseSquare x ∂(r ^ a • μ.map (fun x => r • x)).variation = ENNReal.ofReal (r ^ (a - 2)) * ∫⁻ x, inverseSquare x ∂μ.variation := by
  rw [sub_eq_add_neg]
  refine signed_homogeneous_dilate μ hr a (-2) _ inverseSquare_measurable fun x => ?_
  rw [inverseSquare, inverseSquare, enorm_smul, mul_pow, Real.enorm_eq_ofReal hr.le, ENNReal.mul_inv, ← ENNReal.ofReal_pow hr.le, Real.rpow_neg hr.le, Real.rpow_two, ENNReal.ofReal_inv_of_pos (by positivity)] <;> first | exact Or.inl (by positivity) | exact Or.inl (by finiteness)

end Phi44Eps.Proofs.Bounds
