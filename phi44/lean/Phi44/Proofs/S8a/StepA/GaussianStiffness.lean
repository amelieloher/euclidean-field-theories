module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Phi44.Proofs.S8a.StepA.GaussianMoment
import Phi44.Proofs.S8a.StepA.GaussianTilt

/-!
# Differentiating Gaussian averages with respect to the covariance

The quadratic precision insertion is converted into the covariance
derivative contracted against the Hessian (paper line 2072).
-/

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem stepA_curry_expand (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ι → ℝ) ℝ)
    (u v : ι → ℝ) :
    T ![u, v] = ∑ j, ∑ i, u j * (v i * T ![Pi.single j 1, Pi.single i 1]) := by
  have he (x y : ι → ℝ) : (T.curryLeft x) (fun _ => y) = T ![x, y] := by
    rw [ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    ext a
    fin_cases a <;> rfl
  rw [← he]
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j)) = u j • Pi.single j (1 : ℝ) by rw [← Pi.single_smul', smul_eq_mul, mul_one]]
  rw [map_smul, _root_.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  let L := continuousMultilinearCurryFin1 ℝ (ι → ℝ) ℝ (T.curryLeft (Pi.single j 1))
  have hL (x : ι → ℝ) : L x = T ![Pi.single j 1, x] := by
    rw [← he]
    change (T.curryLeft (Pi.single j 1)) (Fin.snoc 0 x) = _
    congr 1
  rw [he, ← hL]
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (v i)) = v i • Pi.single i (1 : ℝ) by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]]
  rw [map_smul, smul_eq_mul, hL]

private theorem stepA_precisionInsertion {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (A : ι → ι → ℝ) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {B a : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ x, ‖F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B * Real.exp (a * ‖x‖)) :
    let μ := (multivariateGaussian 0 C).map WithLp.ofLp
    let Am : Matrix ι ι ℝ := A
    (∫ x, F x * stepA_quadCLM x A ∂μ) - (∫ x, F x ∂μ) * ∫ x, stepA_quadCLM x A ∂μ =
      1 / 2 * ∑ i, ∑ j, (-(C * Am * C)) i j *
        ∫ x, iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1] ∂μ := by
  intro μ Am
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  have hμ : IsGaussian μ := by
    change IsGaussian ((multivariateGaussian 0 C).map e)
    infer_instance
  let Tf (i j : ι) := ∫ x, x i * (x j * F x) ∂μ
  let Uf (i j : ι) := ∫ x, iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1] ∂μ
  have hi {G : (ι → ℝ) → ℝ} (hG : Continuous G) {E b : ℝ} (hE : 0 ≤ E)
      (hb : ∀ x, ‖G x‖ ≤ E * Real.exp (b * ‖x‖)) (i j : ι) :
      Integrable (fun x => x i * (x j * G x)) μ := by
    refine stepA_integrable_of_polyExp μ (a := b)
      ((continuous_apply i).mul ((continuous_apply j).mul hG)) hE 2 fun x => ?_
    have h (k : ι) : ‖x k‖ ≤ 1 + ‖x‖ := (norm_le_pi_norm x k).trans (le_add_of_nonneg_left zero_le_one)
    rw [norm_mul, norm_mul, ← mul_assoc, pow_two]
    calc
      _ ≤ ((1 + ‖x‖) * (1 + ‖x‖)) * (E * Real.exp (b * ‖x‖)) :=
        mul_le_mul (mul_le_mul (h i) (h j) (norm_nonneg _) (by positivity))
          (hb x) (norm_nonneg _) (by positivity)
      _ = _ := by ac_rfl
  have hI₀ (i j : ι) : Integrable (fun x => x i * x j) μ := by
    simpa only [mul_one] using hi (G := fun _ => 1) continuous_const (E := 1) (b := 0)
      (by norm_num) (fun _ => by simp) i j
  have hI₁ (i j : ι) : Integrable (fun x => x i * (x j * F x)) μ := hi hF.continuous hB h₀ i j
  have hI₂ (i j : ι) :
      Integrable (fun x => iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1]) μ := by
    let V : Fin 2 → ι → ℝ := ![Pi.single j 1, Pi.single i 1]
    let K : ℝ := ∏ k, ‖V k‖
    have hc : Continuous (fun x => iteratedFDeriv ℝ 2 F x V) :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ V).continuous.comp
        (hF.continuous_iteratedFDeriv le_rfl)
    exact (stepA_gaussian_tilt_deriv μ hc (mul_nonneg hB (show 0 ≤ K by positivity)) (a := a)
      fun x => ((iteratedFDeriv ℝ 2 F x).le_opNorm V).trans (by
        rw [mul_right_comm B]; exact mul_le_mul_of_nonneg_right (h₂ x) (show 0 ≤ K by positivity))).2.2
  have hm (r s : ι) : (∫ x, x r * x s ∂μ) = C r s := by
    have hz : iteratedFDeriv ℝ 2 (fun _ : ι → ℝ => (1 : ℝ)) = 0 :=
      iteratedFDeriv_const_of_ne (by decide) _
    have h := stepA_centered_coordinateProduct hC (fun _ => (1 : ℝ)) contDiff_const
      (B := 1) (a := 0) (by norm_num) (fun _ => by simp)
      (fun _ => by simp) (fun _ => by simp [hz]) r s
    have h' : (∫ x, x r * (x s * (1 : ℝ)) ∂μ) - C r s * (∫ _ : ι → ℝ, (1 : ℝ) ∂μ) =
        ∫ x, iteratedFDeriv ℝ 2 (fun _ : ι → ℝ => (1 : ℝ)) x
          ![C *ᵥ Pi.single s 1, C *ᵥ Pi.single r 1] ∂μ := h
    simpa [hz, sub_eq_zero] using h'
  have hg (x : ι → ℝ) :
      stepA_quadCLM x A = ∑ r, ∑ s, (-(A r s) / 2) * (x r * x s) := by
    simp only [stepA_quadCLM, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hf (x : ι → ℝ) :
      F x * stepA_quadCLM x A = ∑ r, ∑ s, (-(A r s) / 2) * (x r * (x s * F x)) := by
    rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [funext hf, funext hg]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => (hI₁ r s).const_mul _),
    integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => (hI₀ r s).const_mul _)]
  simp_rw [integral_finsetSum _ (fun s _ => (hI₁ _ s).const_mul _),
    integral_finsetSum _ (fun s _ => (hI₀ _ s).const_mul _), integral_const_mul, hm]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum _ _ (∫ x, F x ∂μ), ← Finset.sum_sub_distrib]
  have hentry (r s : ι) :
      (-(A r s) / 2) * Tf r s - (∫ x, F x ∂μ) * ((-(A r s) / 2) * C r s) =
        ∑ j, ∑ i, (-(A r s) / 2) * (C j s * (C i r * Uf i j)) := by
    rw [show (-(A r s) / 2) * Tf r s - (∫ x, F x ∂μ) * ((-(A r s) / 2) * C r s) =
      (-(A r s) / 2) * (Tf r s - C r s * ∫ x, F x ∂μ) by ring]
    have h := stepA_centered_coordinateProduct hC F hF hB h₀ h₁ h₂ r s
    change Tf r s - C r s * (∫ x, F x ∂μ) =
      ∫ x, iteratedFDeriv ℝ 2 F x ![C *ᵥ Pi.single s 1, C *ᵥ Pi.single r 1] ∂μ at h
    rw [h]
    have hexp (x : ι → ℝ) :
        iteratedFDeriv ℝ 2 F x ![C *ᵥ Pi.single s 1, C *ᵥ Pi.single r 1] =
          ∑ j, ∑ i, C j s * (C i r * iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1]) := by
      simpa only [mulVec_single_one, Matrix.col, Matrix.transpose_apply] using
        stepA_curry_expand (iteratedFDeriv ℝ 2 F x) (C *ᵥ Pi.single s 1) (C *ᵥ Pi.single r 1)
    rw [funext hexp]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => ((hI₂ i j).const_mul _).const_mul _)]
    simp_rw [integral_finsetSum _ (fun i _ => ((hI₂ i _).const_mul _).const_mul _), integral_const_mul, Finset.mul_sum]
    rfl
  change (∑ r, ∑ s, ((-(A r s) / 2) * Tf r s - (∫ x, F x ∂μ) * ((-(A r s) / 2) * C r s))) = _
  simp_rw [hentry]
  let Q (r s j i : ι) := (-(A r s) / 2) * (C j s * (C i r * Uf i j))
  change (∑ r, ∑ s, ∑ j, ∑ i, Q r s j i) = _
  calc
    _ = ∑ r, ∑ j, ∑ s, ∑ i, Q r s j i :=
      Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ j, ∑ r, ∑ s, ∑ i, Q r s j i := Finset.sum_comm
    _ = ∑ j, ∑ r, ∑ i, ∑ s, Q r s j i :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ r, ∑ s, Q r s j i :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ r, ∑ s, Q r s j i := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      unfold Q Uf Am
      rw [hC.posSemidef.isHermitian.isSymm.apply j r]
      ring

private theorem stepA_covarianceDerivative {C : ℝ → Matrix ι ι ℝ} {ν : ℝ}
    (hC : ∀ᶠ u in 𝓝 ν, (C u).PosDef) {A' C' : ι → ι → ℝ}
    (hCd : HasDerivAt (fun u => (C u : ι → ι → ℝ)) C' ν)
    (hAd : HasDerivAt (fun u => ((C u)⁻¹ : Matrix ι ι ℝ) : ℝ → ι → ι → ℝ) A' ν) :
    let A : Matrix ι ι ℝ := A'
    let D : Matrix ι ι ℝ := C'
    D = -(C ν * A * C ν) := by
  intro A D
  have hc : (C ν).PosDef := hC.self_of_nhds
  have hunit := fun u (hu : (C u).PosDef) => isUnit_iff_ne_zero.mpr hu.det_pos.ne'
  have hsum : A * C ν + (C ν)⁻¹ * D = 0 := by
    ext i j
    have hc' (k : ι) := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hCd) k)) j
    have ha' (k : ι) := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hAd) i)) k
    have hprod := HasDerivAt.sum (u := (Finset.univ : Finset ι)) (fun k _ => (ha' k).mul (hc' k))
    have hz : HasDerivAt (fun u => ((C u)⁻¹ * C u) i j) 0 ν := by
      refine (hasDerivAt_const ν ((1 : Matrix ι ι ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [hC] with u hu
      rw [nonsing_inv_mul _ (hunit u hu)]
    rw [show (∑ k, (fun u => (C u)⁻¹ i k) * fun u => C u k j) =
        (fun u => ((C u)⁻¹ * C u) i j) by
      funext u
      simp only [Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply]] at hprod
    have he := hprod.unique hz
    rw [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa only [Finset.sum_add_distrib] using he
  have hh : C ν * A * C ν + D = 0 := by
    have hm := congrArg (fun M => C ν * M) hsum
    rwa [mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (hunit ν hc),
      one_mul, mul_zero] at hm
  exact eq_neg_of_add_eq_zero_right hh

/-- Gaussian covariance differentiation for exponentially bounded
observables and their first two derivatives. The derivative of the
covariance appears once, contracted with the averaged Hessian. -/
public theorem stepA_gaussian_covariance_deriv {C : ℝ → Matrix ι ι ℝ} {ν : ℝ}
    (hC : ∀ᶠ u in 𝓝 ν, (C u).PosDef) {A' C' : ι → ι → ℝ}
    (hCd : HasDerivAt (fun u => (C u : ι → ι → ℝ)) C' ν)
    (hAd : HasDerivAt (fun u => ((C u)⁻¹ : Matrix ι ι ℝ) : ℝ → ι → ι → ℝ) A' ν)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {B a : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ x, ‖F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B * Real.exp (a * ‖x‖)) :
    let μ := (multivariateGaussian 0 (C ν)).map WithLp.ofLp
    HasDerivAt (fun u => ∫ x, F x ∂(multivariateGaussian 0 (C u)).map WithLp.ofLp)
      (1 / 2 * ∑ i, ∑ j, C' i j *
        ∫ x, iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1] ∂μ) ν := by
  intro μ
  have h := stepA_gaussian_precision_deriv hC hAd hF.continuous hB h₀
  refine h.congr_deriv ?_
  have hi := stepA_precisionInsertion hC.self_of_nhds A' hF hB h₀ h₁ h₂
  rw [hi]
  let D : Matrix ι ι ℝ := C'
  have hD : D = -(C ν * (show Matrix ι ι ℝ from A') * C ν) :=
    stepA_covarianceDerivative hC hCd hAd
  change _ = 1 / 2 * ∑ i, ∑ j, D i j *
    ∫ x, iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1] ∂μ
  rw [hD]

end Phi44.Proofs
