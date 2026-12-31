module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# b.gaussian-measure

p.obs.gaussian/identity uses the quadratic integral and affine Gaussian image (L1114,
L1137–1142). p.exp.product/density and l.exp.weights use the positive marginal density,
polynomial moments and quadratic exponential moment (L1507–1514, L1583–1596).
l.step.contract/tail and l.step.restore/moments use maximum tails and moments on
the exceptional event (L1818–1824, L2026–2038). e.loc.pin/lower uses the maximum
tail in a pinned chart (L3170–3179). x.s89.conditional and p.spin.div/i use translation
of the Gaussian input (L3291–3302, L3322–3326).
l.lift.inverse/local and u.s1011.gauss-bounds use means, covariances, integration by parts,
moments and maxima (L3950, L3958–3979). The integration by parts also serves
b.gaussian-homotopy. All matrix indices are finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace SigmaModel.Bg

noncomputable section

/-- The Mathlib Gaussian law in ordinary coordinates, for the Lebesgue-density formula. -/
def gaussianCoords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp

/-- Integral with a linear source and a positive precision A supplied by the coercive
quadratic form. The joint exponential is integrable. Port balaban-lean (Apache-2.0,
`LICENSE`), `Balaban/Gaussian/Integral.lean:integral_cexp_quadratic_form`, at real sources. -/
def GaussianQuadraticIntegral.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (j : ι → ℝ), A.PosDef →
    let f := fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2 + j ⬝ᵥ x)
    Integrable f ∧
      (∫ x, f x) = (Real.sqrt A.det)⁻¹ *
        (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp ((j ⬝ᵥ (A⁻¹ *ᵥ j)) / 2)

/-- Density for nondegenerate Gaussian coordinates, including moving frames at
L1509–1514 where the covariance has a positive spectral lower bound.
Proof route: change variables from the product standard Gaussian. A centered reference is
the formalization of the four-dimensional model, `lean/Phi44/Proofs/S7/Entry/Gaussian.lean:gaussian_density`
. -/
def GaussianDensity.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ) (S : Matrix ι ι ℝ),
    S.PosDef →
    gaussianCoords m S = volume.withDensity (fun x =>
      ENNReal.ofReal ((Real.sqrt S.det * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ *
        Real.exp (-((x - m) ⬝ᵥ (S⁻¹ *ᵥ (x - m))) / 2)))

/-- Image law for an affine sample, including projections with singular covariance
(L1114, L1202, L1333). Coordinate restrictions are already in Mathlib as
`measurePreserving_restrict₂_multivariateGaussian`. The caller supplies S ≥ 0
from the covariance construction. -/
def GaussianAffineImage.Stmt : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ)
    (S : Matrix ι ι ℝ) (A : Matrix κ ι ℝ), S.PosSemidef →
    let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
    (multivariateGaussian m S).map (fun x => b + L x) =
      multivariateGaussian (b + L m) (A * S * Aᵀ)

/-- The joint exponential moment in L1583–1596. The caller obtains K from the
upper covariance bound at L1167 and principal restriction. The right side depends
only on the real coordinate count. The centered covariance may be singular. The bound by the
trace is the one used in `e.loc.pin` (L3168). -/
def GaussianExponentialMoment.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (K a : ℝ),
    S.PosSemidef → 0 ≤ K → 0 ≤ a → 4 * a * K ≤ 1 →
    (∀ x : ι → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ K * (x ⬝ᵥ x)) →
    let f := fun x : EuclideanSpace ℝ ι => Real.exp (a * ‖x‖ ^ 2)
    let ν := multivariateGaussian 0 S
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) ∧
      (∫ x, f x ∂ν) ≤ Real.exp (2 * a * S.trace)

/-- A polynomial moment with polynomial dependence on the number of coordinates.
C depends only on r. The caller supplies K as an upper bound for coordinate
variances (L1514, L3967). Qualitative moments are in Mathlib as `IsGaussian.memLp_id`. -/
def GaussianPolynomialMoment.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (K : ℝ),
    S.PosSemidef → 0 ≤ K → (∀ i, S i i ≤ K) →
    let f := fun x : EuclideanSpace ℝ ι => (1 + ‖x‖) ^ r
    let ν := multivariateGaussian 0 S
    Integrable f ν ∧
      (∫ x, f x ∂ν) ≤ C * (1 + (Fintype.card ι : ℝ)) ^ r * (1 + Real.sqrt K) ^ r

/-- Union bound for centered Gaussian coordinate maxima (L3979).
K is a positive common bound on the variances. It can be used for groups of spin
components by taking the coordinate index to include the spin component. -/
def GaussianCoordinateTail.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (K t : ℝ),
    S.PosSemidef → 0 < K → 0 ≤ t → (∀ i, S i i ≤ K) →
    multivariateGaussian 0 S {x | ∃ i, t ≤ |x i|} ≤
      ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2) / (2 * K)))

/-- Gaussian integration by parts with the score in the inverse covariance.
The Gaussian inputs at L3958 have positive precision on the tangent frames.
The polynomial bounds there imply all three integrability premises.
Reference: the formalization of the four-dimensional model,
`lean/Phi44/Proofs/S8a/StepA/GaussianIBP.lean:stepA_gaussian_ibp`
. -/
def GaussianIBP.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ) (v : ι → ℝ),
    S.PosDef → Differentiable ℝ F →
    let ν := gaussianCoords 0 S
    let D := fun x => fderiv ℝ F x v
    let W := fun x => (v ⬝ᵥ (S⁻¹ *ᵥ x)) * F x
    Integrable F ν → Integrable D ν → Integrable W ν →
    (∫ x, D x ∂ν) = ∫ x, W x ∂ν

end

end SigmaModel.Bg
