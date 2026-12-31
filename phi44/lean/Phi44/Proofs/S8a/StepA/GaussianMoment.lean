module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Phi44.Proofs.S8a.StepA.GaussianIBP
import Phi44.Proofs.S8a.StepA.GaussianTilt

/-!
# Centered Gaussian coordinate products

Two integrations by parts turn the insertion of a centered coordinate
product into a second derivative in the covariance column directions.
-/

open Matrix MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
public theorem stepA_integrable_of_polyExp (μ : Measure (ι → ℝ)) [IsGaussian μ]
    {F : (ι → ℝ) → ℝ} (hF : Continuous F) {B a : ℝ} (hB : 0 ≤ B)
    (n : ℕ) (hbound : ∀ x, ‖F x‖ ≤ B * (1 + ‖x‖)^n * Real.exp (a * ‖x‖)) :
    Integrable F μ := by
  refine (stepA_gaussian_tilt_deriv μ hF hB (a := a + n) fun x => (hbound x).trans ?_).2.2
  rw [add_mul, Real.exp_add, mul_assoc, Real.exp_nat_mul, mul_comm (Real.exp (a * ‖x‖))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp ‖x‖) _) (by positivity)) hB

/-- The covariance-column form of the second-order Gaussian integration
by parts formula. Its integrability follows from the indicated growth
of the value and of the first two derivatives. -/
public theorem stepA_centered_coordinateProduct {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (F : (ι → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    {B a : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ x, ‖F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B * Real.exp (a * ‖x‖))
    (i j : ι) :
    let μ := (multivariateGaussian 0 C).map WithLp.ofLp
    let v := C *ᵥ Pi.single i 1
    let w := C *ᵥ Pi.single j 1
    (∫ x, x i * (x j * F x) ∂μ) - C i j * (∫ x, F x ∂μ) =
      ∫ x, iteratedFDeriv ℝ 2 F x ![w, v] ∂μ := by
  intro μ v w
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  have hμ : IsGaussian μ := by
    change IsGaussian ((multivariateGaussian 0 C).map e)
    infer_instance
  let l (u x : ι → ℝ) := u ⬝ᵥ (C⁻¹ *ᵥ x)
  have hcol (a : ι) (x : ι → ℝ) : l (C *ᵥ Pi.single a 1) x = x a := by
    unfold l
    rw [← dotProduct_transpose_mulVec, transpose_nonsing_inv, hC.posSemidef.isHermitian.isSymm.eq, mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'), one_mulVec, dotProduct_single, mul_one]
  have hwv : l w v = C i j := by
    rw [show w = C *ᵥ Pi.single j 1 from rfl, hcol]
    rw [show v = C *ᵥ Pi.single i 1 from rfl, mulVec_single_one]
    exact hC.posSemidef.isHermitian.isSymm.apply _ _
  have hx (x : ι → ℝ) (k : ι) : ‖x k‖ ≤ 1 + ‖x‖ :=
    (norm_le_pi_norm x k).trans (le_add_of_nonneg_left zero_le_one)
  have hpart (x : ι → ℝ) : ‖fderiv ℝ F x v‖ ≤ (B * ‖v‖) * Real.exp (a * ‖x‖) := by
    rw [mul_right_comm B]
    exact ((fderiv ℝ F x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h₁ x) (norm_nonneg _))
  have hcpart : Continuous (fun x => fderiv ℝ F x v) :=
    ((hF.fderiv_right (m := 1) (by decide)).continuous).clm_apply continuous_const
  have he (x : ι → ℝ) : fderiv ℝ (fun y => fderiv ℝ F y v) x w = iteratedFDeriv ℝ 2 F x ![w, v] := by
    rw [iteratedFDeriv_two_apply]
    have hd := ((hF.fderiv_right (m := 1) (by decide)).differentiable (by decide) x).hasFDerivAt
    have := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd
    exact congrArg (fun (T : (ι → ℝ) →L[ℝ] ℝ) => T w) this.fderiv
  have h0i : Integrable F μ :=
    (stepA_gaussian_tilt_deriv μ hF.continuous hB h₀).2.2
  have h1i : Integrable (fun x => x j * F x) μ := by
    refine stepA_integrable_of_polyExp μ (a := a) ((continuous_apply j).mul hF.continuous) hB 1 fun x => ?_
    rw [norm_mul, pow_one]
    calc
      _ ≤ (1 + ‖x‖) * (B * Real.exp (a * ‖x‖)) :=
        mul_le_mul (hx x j) (h₀ x) (norm_nonneg _) (by positivity)
      _ = _ := by ac_rfl
  have h2i : Integrable (fun x => x i * (x j * F x)) μ := by
    refine stepA_integrable_of_polyExp μ (a := a) ((continuous_apply i).mul ((continuous_apply j).mul hF.continuous))
      hB 2 fun x => ?_
    rw [norm_mul, norm_mul, ← mul_assoc, pow_two]
    calc
      _ ≤ ((1 + ‖x‖) * (1 + ‖x‖)) * (B * Real.exp (a * ‖x‖)) :=
        mul_le_mul (mul_le_mul (hx x i) (hx x j) (norm_nonneg _) (by positivity))
          (h₀ x) (norm_nonneg _) (by positivity)
      _ = _ := by ac_rfl
  have h3i : Integrable (fun x => fderiv ℝ F x v) μ :=
    (stepA_gaussian_tilt_deriv μ hcpart (mul_nonneg hB (norm_nonneg v)) hpart).2.2
  have h4i : Integrable (fun x => x j * fderiv ℝ F x v) μ := by
    refine stepA_integrable_of_polyExp μ (a := a) ((continuous_apply j).mul hcpart) (mul_nonneg hB (norm_nonneg v)) 1 fun x => ?_
    rw [norm_mul, pow_one]
    calc
      _ ≤ (1 + ‖x‖) * ((B * ‖v‖) * Real.exp (a * ‖x‖)) :=
        mul_le_mul (hx x j) (hpart x) (norm_nonneg _) (by positivity)
      _ = _ := by ac_rfl
  have h5i : Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ F y v) x w) μ := by
    simp_rw [he]
    have hc : Continuous (fun x => iteratedFDeriv ℝ 2 F x ![w, v]) :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ ![w, v]).continuous.comp
        (hF.continuous_iteratedFDeriv le_rfl)
    let L : ℝ := ∏ k, ‖(![w, v] : Fin 2 → ι → ℝ) k‖
    refine (stepA_gaussian_tilt_deriv μ hc (mul_nonneg hB (show 0 ≤ L by positivity))
      (a := a) fun x => ?_).2.2
    exact ((iteratedFDeriv ℝ 2 F x).le_opNorm _).trans (by
      rw [mul_right_comm B]
      exact mul_le_mul_of_nonneg_right (h₂ x) (show 0 ≤ L by positivity))
  have hi (x : ι → ℝ) : l v x = x i := hcol i x
  have hj (x : ι → ℝ) : l w x = x j := hcol j x
  have h := stepA_gaussian_ibp_two hC F hF v w
  change Integrable F μ → Integrable (fun x => l w x * F x) μ →
      Integrable (fun x => l v x * (l w x * F x)) μ →
      Integrable (fun x => fderiv ℝ F x v) μ →
      Integrable (fun x => l w x * fderiv ℝ F x v) μ →
      Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ F y v) x w) μ →
      (∫ x, l v x * (l w x * F x) ∂μ) - l w v * (∫ x, F x ∂μ) =
        ∫ x, fderiv ℝ (fun y => fderiv ℝ F y v) x w ∂μ at h
  simp only [hwv, hi, hj, he] at h
  exact h h0i h1i h2i h3i h4i (by simpa only [he] using h5i)

end Phi44.Proofs
