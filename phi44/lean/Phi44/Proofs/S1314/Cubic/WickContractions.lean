module

public import Phi44.Proofs.S1314.Cubic.GaussianStein
public import Phi44.Proofs.S1314.Cubic.WickDomain

/-!
# Wick contractions by the Gaussian adjoint

Multiplication by a coordinate minus the covariance times the
gradient is the adjoint of the covariance-weighted derivative.
Applying it to a quadratic Wick product gives the full cubic
contraction in line 4853.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ENNReal ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

@[expose] public noncomputable def cubicCovGradient (C : Matrix X X ℝ) (i : X)
    (F : (X → ℝ) → ℝ) (φ : X → ℝ) : ℝ :=
  ∑ j, C i j * sitePartial j F φ

@[expose] public noncomputable def cubicWickRaise (C : Matrix X X ℝ) (i : X)
    (F : (X → ℝ) → ℝ) (φ : X → ℝ) : ℝ :=
  φ i * F φ - cubicCovGradient C i F φ

public theorem cubic_partial_product_real {F G : (X → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (j : X) (φ : X → ℝ) :
    sitePartial j (fun ψ => F ψ * G ψ) φ = sitePartial j F φ * G φ + F φ * sitePartial j G φ := by
  unfold sitePartial
  have he := ((hF φ).hasFDerivAt.mul (hG φ).hasFDerivAt).fderiv
  rw [show fderiv ℝ (fun ψ => F ψ * G ψ) φ = _ from he]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

omit [Fintype X] in
public theorem cubic_coordinate_partial (i j : X) (φ : X → ℝ) :
    sitePartial j (fun ψ => ψ i) φ = if i = j then 1 else 0 := by
  unfold sitePartial
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) i) φ (Pi.single j 1) = _
  rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) i).fderiv]
  simp only [ContinuousLinearMap.proj_apply, Pi.single_apply]

private theorem cubic_covGradient_coord (C : Matrix X X ℝ) (i j : X) (φ : X → ℝ) :
    cubicCovGradient C i (fun ψ => ψ j) φ = C i j := by
  simp only [cubicCovGradient, cubic_coordinate_partial, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

/-- Raising the constant, linear, and quadratic test polynomials gives
the first three Wick products of coordinates. -/
public theorem cubic_wick_raise_powers (C : Matrix X X ℝ) (_hC : C.IsSymm) (i j k : X) (φ : X → ℝ) :
    cubicWickRaise C i (fun _ => 1) φ = φ i ∧
    cubicWickRaise C i (fun ψ => ψ j) φ = φ i * φ j - C i j ∧
    cubicWickRaise C i (fun ψ => ψ j * ψ k - C j k) φ =
      wickProduct (fun x y => C x y) 3 ![i, j, k] φ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cubicWickRaise, cubicCovGradient, sitePartial]
  · simp only [cubicWickRaise, cubic_covGradient_coord]
  · have hpartial (a : X) : sitePartial a (fun ψ : X → ℝ => ψ j * ψ k - C j k) φ =
        (if j = a then 1 else 0) * φ k + φ j * (if k = a then 1 else 0) := by
      have hh := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) j).hasFDerivAt (x := φ)).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) k).hasFDerivAt (x := φ))).sub_const (C j k)).fderiv
      unfold sitePartial
      rw [show fderiv ℝ (fun ψ : X → ℝ => ψ j * ψ k - C j k) φ = _ from hh]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply]
      ring
    have hh : cubicCovGradient C i (fun ψ => ψ j * ψ k - C j k) φ = C i j * φ k + φ j * C i k := by
      simp only [cubicCovGradient, hpartial, mul_add, sum_add_distrib, mul_ite, ite_mul, mul_one, one_mul,
        mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
      ring
    have hwick : wickProduct (fun x y => C x y) 3 ![i, j, k] φ = _ := cubic_wick_three C i j k φ
    rw [hwick, cubicWickRaise, hh]
    ring

private theorem cubic_gaussian_stein_real (C : Matrix X X ℝ) (hC : C.PosDef)
    (F : (X → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (hF₂ : MemLp (fun φ => (F φ : ℂ)) 2 (gibbsLaw (cubicQuadratic C⁻¹)))
    (hG₂ : ∀ i, MemLp (fun φ => (sitePartial i F φ : ℂ)) 2 (gibbsLaw (cubicQuadratic C⁻¹)))
    (i : X) :
    (∫ φ, F φ * φ i ∂gibbsLaw (cubicQuadratic C⁻¹)) =
      ∫ φ, cubicCovGradient C i F φ ∂gibbsLaw (cubicQuadratic C⁻¹) := by
  let μ := gibbsLaw (cubicQuadratic C⁻¹)
  have hP : IsProbabilityMeasure μ := (cubic_gaussian_gibbs C hC).1.isProbabilityMeasure
  let G (φ : X → ℝ) := (F φ : ℂ)
  have hc : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hF
  have hg (j : X) (φ : X → ℝ) : partialAt G j φ = (sitePartial j F φ : ℂ) := by
    unfold partialAt sitePartial G
    exact congrArg (fun L : (X → ℝ) →L[ℝ] ℂ => L (Pi.single j 1))
      (Complex.ofRealCLM.hasFDerivAt.comp φ (hF.differentiable (by simp) φ).hasFDerivAt).fderiv
  have hm (j : X) : MemLp (partialAt G j) 2 μ := by
    rw [funext (hg j)]
    exact hG₂ j
  have hw := cubic_smooth_weakGrad μ G hc hF₂ hm
  have hs := cubic_gaussian_stein C hC G (fun φ j => partialAt G j φ) hw i
  simp only [hg, G] at hs
  have ht (j : X) : Integrable (fun φ => C i j * sitePartial j F φ) μ :=
    ((hG₂ j).re.integrable (by norm_num)).const_mul _
  unfold cubicCovGradient
  rw [integral_finsetSum _ (fun j _ => ht j)]
  simp only [integral_const_mul]
  apply Complex.ofReal_injective
  push_cast
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal] using hs

/-- Pairing with a raised polynomial is equivalent to pairing with
the covariance-weighted derivative of the other factor. -/
public theorem cubic_gaussian_raise_adjoint (C : Matrix X X ℝ) (hC : C.PosDef)
    (F G : (X → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hFG : MemLp (fun φ => (F φ * G φ : ℝ)) 2 (gibbsLaw (cubicQuadratic C⁻¹)))
    (hFGd : ∀ j, MemLp (fun φ => (sitePartial j (fun ψ => F ψ * G ψ) φ : ℂ)) 2
      (gibbsLaw (cubicQuadratic C⁻¹)))
    (h₁ : ∀ j, Integrable (fun φ => sitePartial j F φ * G φ) (gibbsLaw (cubicQuadratic C⁻¹)))
    (h₂ : ∀ j, Integrable (fun φ => F φ * sitePartial j G φ) (gibbsLaw (cubicQuadratic C⁻¹)))
    (h₃ : ∀ j, Integrable (fun φ => φ j * F φ * G φ) (gibbsLaw (cubicQuadratic C⁻¹)))
    (i : X) :
    (∫ φ, cubicWickRaise C i F φ * G φ ∂gibbsLaw (cubicQuadratic C⁻¹)) =
      ∫ φ, F φ * cubicCovGradient C i G φ ∂gibbsLaw (cubicQuadratic C⁻¹) := by
  let μ := gibbsLaw (cubicQuadratic C⁻¹)
  let A (φ : X → ℝ) := ∑ j, C i j * (sitePartial j F φ * G φ)
  let B (φ : X → ℝ) := ∑ j, C i j * (F φ * sitePartial j G φ)
  let U (φ : X → ℝ) := φ i * F φ * G φ
  have ht := cubic_gaussian_stein_real C hC (fun φ => F φ * G φ) (hF.mul hG) hFG.ofReal hFGd i
  have hp (φ : X → ℝ) : cubicCovGradient C i (fun ψ => F ψ * G ψ) φ = A φ + B φ := by
    unfold cubicCovGradient A B
    simp only [cubic_partial_product_real (hF.differentiable (by simp)) (hG.differentiable (by simp)),
      mul_add, sum_add_distrib]
  have hU (φ : X → ℝ) : F φ * G φ * φ i = U φ := by dsimp [U]; ring
  have hiA : Integrable A μ := integrable_finsetSum _ fun j _ => (h₁ j).const_mul _
  have hiB : Integrable B μ := integrable_finsetSum _ fun j _ => (h₂ j).const_mul _
  simp only [hU, hp] at ht
  change (∫ φ, cubicWickRaise C i F φ * G φ ∂μ) = ∫ φ, F φ * cubicCovGradient C i G φ ∂μ
  have hg (φ : X → ℝ) : cubicWickRaise C i F φ * G φ = U φ - A φ := by
    simp only [cubicWickRaise, cubicCovGradient, U, A, sub_mul, Finset.sum_mul, mul_assoc]
  have hg' (φ : X → ℝ) : F φ * cubicCovGradient C i G φ = B φ := by
    simp only [cubicCovGradient, B, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [hg, hg']
  rw [integral_sub (h₃ i) hiA, ht]
  change (∫ φ, A φ + B φ ∂μ) - (∫ φ, A φ ∂μ) = ∫ φ, B φ ∂μ
  rw [integral_add hiA hiB, add_sub_cancel_left]

end Phi44.Proofs
