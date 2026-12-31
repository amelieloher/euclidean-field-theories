module

public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# GaussianIBP

Integration by parts at L3958. Adapted from the formalization of the four-dimensional model,
`lean/Phi44/Proofs/S8a/StepA/GaussianIBP.lean` (file licence unspecified in the checkout).
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace SigmaModel.Bg

variable {ι : Type*} [Fintype ι]

private theorem density_fderiv (A : Matrix ι ι ℝ) (hA : Aᵀ = A)
    (c : ℝ) (x v : ι → ℝ) :
    fderiv ℝ (fun y => c * Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / 2)) x v =
      -(v ⬝ᵥ (A *ᵥ x)) * (c * Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2)) := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := A.mulVecLin.toContinuousLinearMap
  let B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
    ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.proj i) ((ContinuousLinearMap.proj i).comp L)
  have he (y z : ι → ℝ) : B y z = y ⬝ᵥ (A *ᵥ z) := by
    simp only [B, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply']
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
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id_eq, he]
  rw [← dotProduct_transpose_mulVec A x v, hA]
  ring_nf

theorem GaussianIBP.proof : GaussianIBP.Stmt := by
  intro ι _ _ S F v hS hF ν D W h₀ h₁ h₂
  let c := (Real.sqrt S.det * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹
  let p (x : ι → ℝ) := c * Real.exp (-(x ⬝ᵥ (S⁻¹ *ᵥ x)) / 2)
  have hν : ν = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
    simpa only [ν, p, c, sub_zero] using GaussianDensity.proof 0 S hS
  have hpc : ContDiff ℝ 1 p := by
    simp only [p, mulVec, dotProduct]
    fun_prop
  have hpn (x : ι → ℝ) : 0 ≤ p x := by
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (by positivity)))
      (Real.exp_nonneg _)
  have hm := hpc.continuous.measurable.ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hdens {f : (ι → ℝ) → ℝ} :
      Integrable f ν ↔ Integrable (fun x => p x * f x) volume := by
    rw [hν]
    simpa only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hm ht (g := f))
  have hA : S⁻¹ᵀ = S⁻¹ := by
    rw [transpose_nonsing_inv, hS.isHermitian.isSymm.eq]
  have hp (x : ι → ℝ) : fderiv ℝ p x v = -(v ⬝ᵥ (S⁻¹ *ᵥ x)) * p x :=
    density_fderiv S⁻¹ hA c x v
  have hvol₁ : Integrable (fun x => fderiv ℝ F x v * p x) volume := by
    simpa only [D, mul_comm] using hdens.mp h₁
  have hvol₂ : Integrable (fun x => F x * fderiv ℝ p x v) volume := by
    convert (hdens.mp h₂).neg using 1
    funext x
    rw [hp, Pi.neg_apply]
    dsimp [W]
    ring
  have hvol₀ : Integrable (fun x => F x * p x) volume := by
    simpa only [mul_comm] using hdens.mp h₀
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hvol₁ hvol₂ hvol₀
    (fun x _ => hF x) (fun x _ => hpc.differentiable (by decide) x)
  have he (f : (ι → ℝ) → ℝ) : (∫ x, f x ∂ν) = ∫ x, p x * f x := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul]
  have hp' : (fun x => F x * fderiv ℝ p x v) = fun x => -(p x * W x) := by
    funext x
    rw [hp]
    dsimp [W]
    ring
  rw [he, he]
  rw [hp', integral_neg, neg_inj] at h
  exact (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans h.symm

end SigmaModel.Bg
