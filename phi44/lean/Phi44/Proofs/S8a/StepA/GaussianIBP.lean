module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Phi44.Proofs.S7.Entry.Gaussian

/-!
# Gaussian integration by parts in a field direction

Use the positive Gaussian density and integrability of the test, its
derivative, and its product with the score. This is the integration by
parts used twice at paper line 2072.
-/

open Matrix MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem stepA_density_deriv (A : Matrix ι ι ℝ) (hA : Aᵀ = A)
    (c : ℝ) (x v : ι → ℝ) :
    fderiv ℝ (fun y => c * Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / 2)) x v =
      -(v ⬝ᵥ (A *ᵥ x)) * (c * Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2)) := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := A.mulVecLin.toContinuousLinearMap
  let B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
    ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.proj i) ((ContinuousLinearMap.proj i).comp L)
  have he (y z : ι → ℝ) : B y z = y ⬝ᵥ (A *ᵥ z) := by
    simp only [B, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    rfl
  have hd := ((B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).const_mul
    (-1 / 2 : ℝ)).exp.const_mul c
  have hf : (fun y => c * Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / 2)) =
      (fun y => c * Real.exp ((-1 / 2 : ℝ) * B (id y) (id y))) := by
    funext y
    rw [id_eq, he]
    congr 2
    ring
  rw [hf, hd.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id_eq, he]
  rw [← dotProduct_transpose_mulVec A x v, hA]
  ring_nf

/-- Gaussian integration by parts with the score written using the inverse
covariance. The three integrability premises justify every integral. -/
public theorem stepA_gaussian_ibp {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (F : (ι → ℝ) → ℝ) (hF : Differentiable ℝ F) (v : ι → ℝ)
    (h₀ : Integrable F ((multivariateGaussian 0 C).map WithLp.ofLp))
    (h₁ : Integrable (fun x => fderiv ℝ F x v) ((multivariateGaussian 0 C).map WithLp.ofLp))
    (h₂ : Integrable (fun x => (v ⬝ᵥ (C⁻¹ *ᵥ x)) * F x)
      ((multivariateGaussian 0 C).map WithLp.ofLp)) :
    ∫ x, fderiv ℝ F x v ∂(multivariateGaussian 0 C).map WithLp.ofLp =
      ∫ x, (v ⬝ᵥ (C⁻¹ *ᵥ x)) * F x ∂(multivariateGaussian 0 C).map WithLp.ofLp := by
  obtain ⟨c, hc, hμ⟩ := Entry.gaussian_density hC
  let p (x : ι → ℝ) := c * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2)
  have hpc : ContDiff ℝ 1 p := by
    simp only [p, dotProduct, mulVec]
    fun_prop
  have hpn (x : ι → ℝ) : 0 ≤ p x := mul_nonneg hc.le (Real.exp_nonneg _)
  have hdens {f : (ι → ℝ) → ℝ} :
      Integrable f ((multivariateGaussian 0 C).map WithLp.ofLp) ↔
      Integrable (fun x => p x * f x) volume := by
    rw [hμ]
    change Integrable f (volume.withDensity fun x => ENNReal.ofReal (p x)) ↔ _
    simpa only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure (ι → ℝ)))
        (hpc.continuous.measurable.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (g := f))
  have hA : C⁻¹ᵀ = C⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hC.posSemidef.isHermitian.isSymm.eq]
  have hp (x : ι → ℝ) : fderiv ℝ p x v = -(v ⬝ᵥ (C⁻¹ *ᵥ x)) * p x :=
    stepA_density_deriv C⁻¹ hA c x v
  have hvol₁ : Integrable (fun x => fderiv ℝ F x v * p x) volume := by
    simpa only [mul_comm] using (hdens.mp h₁)
  have hvol₂ : Integrable (fun x => F x * fderiv ℝ p x v) volume := by
    convert (hdens.mp h₂).neg using 1
    funext x
    rw [hp, Pi.neg_apply]
    ring
  have hvol₀ : Integrable (fun x => F x * p x) volume := by
    simpa only [mul_comm] using (hdens.mp h₀)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hvol₁ hvol₂ hvol₀
    (fun x _ => hF x) (fun x _ => hpc.differentiable (by decide) x)
  have he {f : (ι → ℝ) → ℝ} :
      (∫ x, f x ∂(multivariateGaussian 0 C).map WithLp.ofLp) = ∫ x, p x * f x := by
    rw [hμ]
    change (∫ x, f x ∂volume.withDensity fun x => ENNReal.ofReal (p x)) = _
    rw [integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul]
    · exact hpc.continuous.measurable.ennreal_ofReal
    · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [he, he]
  have hp' : (fun x => F x * fderiv ℝ p x v) =
      fun x => -(p x * ((v ⬝ᵥ (C⁻¹ *ᵥ x)) * F x)) := by
    funext x
    rw [hp]
    ring
  rw [hp', integral_neg, neg_inj] at h
  exact (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)).trans h.symm

/-- Two integrations by parts replace a centered product of Gaussian
scores by a second derivative in the two corresponding directions. -/
public theorem stepA_gaussian_ibp_two {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (F : (ι → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (v w : ι → ℝ) :
    let μ := (multivariateGaussian 0 C).map WithLp.ofLp
    let l (u x : ι → ℝ) := u ⬝ᵥ (C⁻¹ *ᵥ x)
    Integrable F μ →
    Integrable (fun x => l w x * F x) μ →
    Integrable (fun x => l v x * (l w x * F x)) μ →
    Integrable (fun x => fderiv ℝ F x v) μ →
    Integrable (fun x => l w x * fderiv ℝ F x v) μ →
    Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ F y v) x w) μ →
    (∫ x, l v x * (l w x * F x) ∂μ) - l w v * (∫ x, F x ∂μ) =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ F y v) x w ∂μ := by
  intro μ l h0 h1 h2 h3 h4 h5
  let L : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ i, (w i) • ((ContinuousLinearMap.proj i).comp (C⁻¹).mulVecLin.toContinuousLinearMap)
  have he (x : ι → ℝ) : L x = l w x := by
    simp only [L, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rfl
  have hD : Differentiable ℝ F := hF.differentiable (by decide)
  have hDf : Differentiable ℝ (fun x => fderiv ℝ F x v) :=
    ((hF.fderiv_right (m := 1) (by decide)).differentiable (by decide)).clm_apply (differentiable_const v)
  have hder (x : ι → ℝ) :
      fderiv ℝ (fun y => l w y * F y) x v =
        l w v * F x + l w x * fderiv ℝ F x v := by
    simp_rw [← he]
    rw [fderiv_fun_mul (L.differentiableAt) (hD x), L.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hInt : Integrable (fun x => fderiv ℝ (fun y => l w y * F y) x v) μ := by
    simp_rw [hder]
    exact (h0.const_mul _).add h4
  have hleft := stepA_gaussian_ibp hC (fun x => l w x * F x)
    ((show Differentiable ℝ (l w) from (funext he) ▸ L.differentiable).mul hD) v h1 hInt h2
  have hright := stepA_gaussian_ibp hC (fun x => fderiv ℝ F x v) hDf w h3 h5 h4
  simp_rw [hder] at hleft
  rw [integral_add (h0.const_mul _) h4, integral_const_mul, ← hright] at hleft
  linarith only [hleft]

end Phi44.Proofs
