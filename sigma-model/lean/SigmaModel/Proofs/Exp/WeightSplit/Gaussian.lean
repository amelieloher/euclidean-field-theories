module

public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Gaussian separation for WeightSplit (L1485, L1505)

Coordinate marginals with zero cross covariance have a product law.
-/

public section

namespace SigmaModel.ExpWeightSplit

open MeasureTheory ProbabilityTheory Bg

open scoped Matrix

/-- Two coordinate families of a centred Gaussian are independent when their
cross covariance vanishes. -/
theorem gaussian_restrict_indep {I J K : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (P : Matrix I I ℝ) (hP : P.PosSemidef) (j : J → I) (k : K → I)
    (hcross : ∀ a b, P (j a) (k b) = 0) :
    (gaussianCoords 0 P).map (fun z => (z ∘ j, z ∘ k)) =
      (gaussianCoords 0 (P.submatrix j j)).prod (gaussianCoords 0 (P.submatrix k k)) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) P
  let L : EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)
  let F : (I → ℝ) →L[ℝ] (J → ℝ) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (j a)
  let G : (I → ℝ) →L[ℝ] (K → ℝ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (k b)
  have hXY : HasGaussianLaw (fun z : EuclideanSpace ℝ I =>
      (fun a => z.ofLp (j a), fun b => z.ofLp (k b))) μ := by
    have h : HasGaussianLaw (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) μ :=
      IsGaussian.hasGaussianLaw_id
    exact h.map_fun ((F.prod G).comp L)
  have hi := HasGaussianLaw.indepFun_of_covariance_eval hXY (fun a b => by
    change cov[fun z : EuclideanSpace ℝ I => z.ofLp (j a),
      fun z : EuclideanSpace ℝ I => z.ofLp (k b); μ] = 0
    rw [covariance_eval_multivariateGaussian hP, hcross])
  have hj : Measurable (fun z : I → ℝ => z ∘ j) :=
    Measurable.of_eval fun a => measurable_pi_apply (j a)
  have hk : Measurable (fun z : I → ℝ => z ∘ k) :=
    Measurable.of_eval fun b => measurable_pi_apply (k b)
  have hL : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) := L.continuous.measurable
  have hprod := hi.map_prod_eq_prod_map_map (hj.comp hL).aemeasurable
    (hk.comp hL).aemeasurable
  rw [← SpinContraction.centered_gaussian_marginal j P hP,
    ← SpinContraction.centered_gaussian_marginal k P hP]
  simp only [gaussianCoords, WithLp.toLp_zero]
  change (μ.map WithLp.ofLp).map (fun z => (z ∘ j, z ∘ k)) =
    ((μ.map WithLp.ofLp).map (fun z => z ∘ j)).prod
      ((μ.map WithLp.ofLp).map (fun z => z ∘ k))
  rw [Measure.map_map (hj.prodMk hk) hL, Measure.map_map hj hL, Measure.map_map hk hL]
  exact hprod

end SigmaModel.ExpWeightSplit
