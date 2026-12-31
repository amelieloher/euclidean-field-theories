module

public import SigmaModel.Defs.Spins
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# b.gauss-kernel

l.loc.rectangle/i, u.s89.rp-obs and l.loc.tiles/i use the seam factorization
(L2770–2779, L2799, L3220–3239), also used by b.rp. A finite collection of
joining bonds is covered by concatenating the vectors in one Euclidean space.
The lemma `integral_exp_inner` gives the Gaussian MGF and
`kernel_eq` gives the integral factorization. Mathlib supplies
`mgf_id_gaussianReal` and `variance_dual_stdGaussian`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

/-- The real Gaussian factor for a Euclidean source (u), including (u=0). -/
noncomputable def gaussianSeamFactor {ι : Type*} [Fintype ι]
    (u ξ : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (inner ℝ ξ u - ‖u‖ ^ 2 / 2)

/-- The seam factors are square integrable against the standard Gaussian with
explicit squared norm. Use sources (sqrt{eta}q) at L2779, with
(eta>0) from L202. The statement includes dimension zero and zero coupling. -/
def GaussKernel.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι),
    let γ := stdGaussian (EuclideanSpace ℝ ι)
    let K := fun ξ => gaussianSeamFactor u ξ * gaussianSeamFactor v ξ
    Integrable K γ ∧ (∫ ξ, K ξ ∂γ) = Real.exp (inner ℝ u v)

/-- Keep the diagonal normalization in the actual joining factor
(e^{-\beta|q-q'|^2/2}) of L2779. The total squared norm is one for a
probability law of the spins. Take (B(q)=\sqrt{\beta}q) on all seam coordinates.
The premise on (B) follows from coordinate projections. -/
def GaussianJoiningKernel.Stmt : Prop :=
  ∀ {X ι : Type*} [MeasurableSpace X] [Fintype ι] (μ : Measure X)
    [IsProbabilityMeasure μ] (B : X → EuclideanSpace ℝ ι), Measurable B →
    let γ := stdGaussian (EuclideanSpace ℝ ι)
    let A := fun x ξ => Real.exp (-‖B x‖ ^ 2 / 2) * gaussianSeamFactor (B x) ξ
    (∀ x y, Integrable (fun ξ => A x ξ * A y ξ) γ ∧
      (∫ ξ, A x ξ * A y ξ ∂γ) = Real.exp (-‖B x - B y‖ ^ 2 / 2)) ∧
    Integrable (fun p => A p.1 p.2 ^ 2) (μ.prod γ) ∧
      (∫ p, A p.1 p.2 ^ 2 ∂μ.prod γ) = 1

end SigmaModel.Bg
