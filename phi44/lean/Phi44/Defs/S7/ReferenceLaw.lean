module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The law of `φ_m` in the Gaussian reference, and the derivatives of `C_m⁻¹` (paper lines 592, 1659)

* `refLaw b m N ν t`: the centred Gaussian law with covariance `C_m(ν, t)` on the fields of the torus of side `N` at level `m`,
  the law of `φ_m` in the Gaussian chain; its expectation is the paper's `E_{ν,t}` (line 1659). `Mathlib`'s
  `multivariateGaussian` lives on `EuclideanSpace`; we transport it by `WithLp.ofLp`. (It is a Dirac mass if the covariance is
  not positive semidefinite; `Background/ReferenceInvertible` states that `C_m` is positive definite for `ν, t > 0`.)
* `refInvDerivNu`, `refInvDerivT`: the matrices `∂_ν C_m⁻¹(ν, t)` and `∂_t C_m⁻¹(ν, t)`, entry by entry (`deriv`, which is the
  derivative since the entries are smooth for `ν, t > 0`, `Background/ReferenceSmooth`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Phi44

variable (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]

/-- The law of `φ_m` in the Gaussian reference: centred Gaussian with covariance `C_m(ν, t)` (paper lines 592, 1659). -/
noncomputable def refLaw (ν t : ℝ) : Measure (TorusField N) :=
  (multivariateGaussian 0 (refCov b m N ν t)).map WithLp.ofLp

/-- `∂_ν C_m⁻¹(ν, t)`, entry by entry. -/
noncomputable def refInvDerivNu (ν t : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y => deriv (fun ν' => (refCov b m N ν' t)⁻¹ x y) ν

/-- `∂_t C_m⁻¹(ν, t)`, entry by entry. -/
noncomputable def refInvDerivT (ν t : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y => deriv (fun t' => (refCov b m N ν t')⁻¹ x y) t

end Phi44
