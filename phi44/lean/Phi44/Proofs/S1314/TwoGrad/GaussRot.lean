module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Rotation of two independent Euclidean Gaussians for the spectral gap estimate.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal RealInnerProductSpace

namespace Phi44.Proofs.TwoGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Rotate two vectors by a scalar angle. -/
@[expose] public noncomputable def gaussRotation (t : ℝ) (p : E × E) : E × E :=
  (Real.cos t • p.1 + Real.sin t • p.2, -Real.sin t • p.1 + Real.cos t • p.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_rotation_cancel (t : ℝ) (p : E × E) :
    gaussRotation (-t) (gaussRotation t p) = p := by
  let c := Real.cos t
  let s := Real.sin t
  have hc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  apply Prod.ext
  · simp only [gaussRotation, Real.cos_neg, Real.sin_neg, neg_smul]
    change c • (c • p.1 + s • p.2) + -(s • (-(s • p.1) + c • p.2)) = _
    calc
      _ = (c ^ 2 + s ^ 2) • p.1 := by module
      _ = _ := by rw [hc, one_smul]
  · simp only [gaussRotation, Real.cos_neg, Real.sin_neg, neg_neg, neg_smul]
    change s • (c • p.1 + s • p.2) + c • (-(s • p.1) + c • p.2) = _
    calc
      _ = (c ^ 2 + s ^ 2) • p.2 := by module
      _ = _ := by rw [hc, one_smul]

private noncomputable def gauss_rotation_iso (t : ℝ) :
    WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) where
  toFun p := toLp 2 (gaussRotation t (ofLp p))
  invFun p := toLp 2 (gaussRotation (-t) (ofLp p))
  left_inv p := congrArg (toLp 2) (gauss_rotation_cancel t (ofLp p))
  right_inv p := by simpa only [neg_neg] using congrArg (toLp 2) (gauss_rotation_cancel (-t) (ofLp p))
  map_add' p q := by
    change toLp 2 (gaussRotation t (ofLp p + ofLp q)) =
      toLp 2 (gaussRotation t (ofLp p) + gaussRotation t (ofLp q))
    congr 1
    ext <;> simp only [gaussRotation, Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  map_smul' a p := by
    change toLp 2 (gaussRotation t (a • ofLp p)) = toLp 2 (a • gaussRotation t (ofLp p))
    congr 1
    ext <;> simp only [gaussRotation, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul,
      mul_comm a]
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.cos t • (ofLp p).1 + Real.sin t • (ofLp p).2‖ ^ 2 +
      ‖-Real.sin t • (ofLp p).1 + Real.cos t • (ofLp p).2‖ ^ 2 = _
    simp only [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      neg_sq, real_inner_smul_left, real_inner_smul_right]
    change _ = ‖(ofLp p).1‖ ^ 2 + ‖(ofLp p).2‖ ^ 2
    have H := Real.cos_sq_add_sin_sq t
    linear_combination (‖(ofLp p).1‖ ^ 2 + ‖(ofLp p).2‖ ^ 2) * H

private theorem gauss_std_product :
    ((stdGaussian E).prod (stdGaussian E)).map (toLp 2) = stdGaussian (WithLp 2 (E × E)) := by
  apply Measure.ext_of_charFun
  ext p
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  norm_cast
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change -‖(ofLp p).1‖ ^ 2 / 2 + -‖(ofLp p).2‖ ^ 2 / 2 =
    -(‖(ofLp p).1‖ ^ 2 + ‖(ofLp p).2‖ ^ 2) / 2
  ring

/-- Two independent standard Gaussians remain independent and standard under rotation. -/
public theorem gauss_rotation_preserving (t : ℝ) :
    MeasurePreserving (gaussRotation t)
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  have hm : Measurable (gaussRotation (E := E) t) := by
    unfold gaussRotation
    fun_prop
  refine ⟨hm, ?_⟩
  let e := MeasurableEquiv.toLp 2 (E × E)
  apply e.measurableEmbedding.map_injective
  change (((stdGaussian E).prod (stdGaussian E)).map (gaussRotation t)).map (toLp 2) =
    ((stdGaussian E).prod (stdGaussian E)).map (toLp 2)
  have he : (toLp 2) ∘ (gaussRotation (E := E) t) = gauss_rotation_iso t ∘ (toLp 2) := rfl
  have hme : Measurable (@toLp 2 (E × E)) := e.measurable
  rw [Measure.map_map hme hm, he,
    ← Measure.map_map (gauss_rotation_iso t).continuous.measurable hme, gauss_std_product,
    stdGaussian_map]

end Phi44.Proofs.TwoGrad
