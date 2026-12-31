module

public import Phi44.Defs.P1.Critical
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian fields on `ℤ⁴` and translation invariant couplings (Theorem C)

Paper `paper/phi44.tex`, lines 171–182, 3348–3360.

* `IsCenteredGaussianField P K`: `P` is the law of a centred Gaussian field on `ℤ⁴` with covariance `K(x,y)`: `K` is symmetric,
  its quadratic form `gaussianQuadratic K v = ∑_{x,y} v(x)v(y)K(x,y)` is nonnegative, and every finite linear combination
  `∑_x v(x)ψ(x)` is centred Gaussian with variance `gaussianQuadratic K v`. Symmetry and nonnegativity make `toNNReal` exact
  and let polarisation recover `K(x,y)` from the variances (without them `P = δ₀`, `K ≡ −1` satisfied
  the predicate). This determines the law on the product σ-algebra (finite-dimensional laws, Cramér–Wold).
* `criticalCovariance g x y = cov(φ(x), φ(y))` under the critical law.
* `shiftTriple y`, `IsShiftInvariant`: the law of `(φ, ψ, ψ')` is invariant under the simultaneous translations of `ℤ⁴`
  ("translation invariant coupling", line 176; line 3348).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace Phi44

/-- The quadratic form `∑_{x,y} v(x)v(y)K(x,y)` of a kernel on a finitely supported `v`. -/
def gaussianQuadratic (K : Site → Site → ℝ) (v : Site →₀ ℝ) : ℝ :=
  v.sum fun x a => v.sum fun y c => a * c * K x y

/-- `P` is the law of a centred Gaussian field on `ℤ⁴` with covariance `K`: `K` is symmetric with nonnegative quadratic form,
and for every finitely supported `v` the law of `∑_x v(x)ψ(x)` is the centred normal law with variance
`∑_{x,y} v(x)v(y)K(x,y)`. -/
def IsCenteredGaussianField (P : Measure Field) (K : Site → Site → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ x y, K x y = K y x) ∧
    ∀ v : Site →₀ ℝ, 0 ≤ gaussianQuadratic K v ∧
      P.map (finsuppPairing v) = gaussianReal 0 (Real.toNNReal (gaussianQuadratic K v))

/-- The covariance `cov(φ(x), φ(y))` of the critical field. -/
def criticalCovariance (g : ℝ) (x y : Site) : ℝ :=
  (∫ φ, φ x * φ y ∂criticalLaw g) - (∫ φ, φ x ∂criticalLaw g) * (∫ φ, φ y ∂criticalLaw g)

/-- The simultaneous translation of three fields by `y`. -/
def shiftTriple (y : Site) (t : Field × Field × Field) : Field × Field × Field :=
  (shiftField y t.1, shiftField y t.2.1, shiftField y t.2.2)

/-- A law of three fields invariant under the simultaneous translations of `ℤ⁴`. -/
def IsShiftInvariant (P : Measure (Field × Field × Field)) : Prop :=
  ∀ y : Site, P.map (shiftTriple y) = P

end Phi44
