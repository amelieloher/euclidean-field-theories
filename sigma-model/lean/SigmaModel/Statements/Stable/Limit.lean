module

public import SigmaModel.Defs.Stable.Law
public import SigmaModel.Statements.Stable.Flow
public import SigmaModel.Statements.Bg.Sphere.Moments

/-!
# The graph transform and its locally uniform approximation

Node t.mass.graph/limit, L6401–L6406 and L6493–L6498.
-/

@[expose] public section

open Filter MeasureTheory MvPolynomial Topology

namespace SigmaModel

/-- t.mass.graph/limit, L6402–L6406 and L6493–L6497. The compact spin configuration
space and continuity of the signed source and interaction give measurability and
integrability. The same bounds on each compact set of fields give differentiation
under the integral. The value at zero is positive real. -/
def RotorTransformAnalytic.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V),
    (∀ z : V × Fin (d + 1) → ℂ,
      Integrable
        (fun q => Complex.exp (rotorSource z q + (g.interaction q : ℂ)))
        (productUnif V (d + 1))) ∧
    Differentiable ℂ (g.transform (d := d)) ∧
    0 < (g.transform (0 : V × Fin (d + 1) → ℂ)).re

/-- t.mass.graph/limit, L6406 and L6497. The normalized transform is the moment
generating function of the signed source in the actual zero-field probability law.
Continuity and compactness give integrability, and the normalizer is positive by
`RotorTransformAnalytic.Stmt`. -/
def RotorTransformNormalization.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V) (z : V × Fin (d + 1) → ℂ),
    Integrable (fun q => Complex.exp (rotorSource z q)) (g.law (d + 1)) ∧
    g.normalizedTransform z = ∫ q, Complex.exp (rotorSource z q) ∂g.law (d + 1)

/-- t.mass.graph/limit, L6493–L6495. Coordinate coefficients of the free product
have a factorial majorant and converge to the moments giving the Taylor coefficients.
Use `Bg.SphereFreeTransform.Stmt` and the cutoff multipliers of `Bg.laguerreFactor`.
The coordinate products in the integral are continuous and bounded. -/
def RotorFreeCoefficients.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (a : V × Fin (d + 1) →₀ ℕ),
    let factorialProduct := ∏ j ∈ a.support, ((a j).factorial : ℝ)
    let moment := fun q : Config V (d + 1) =>
      ∏ j ∈ a.support,
        ((if j.2 = 0 then Complex.I else 1) * ((q j.1 : Amb (d + 1)) j.2 : ℂ)) ^ a j
    (∀ N : V → ℕ, ‖(rotorProduct (d := d) N).coeff a‖ ≤ factorialProduct⁻¹) ∧
    Tendsto (fun N : V → ℕ => ((rotorProduct (d := d) N).coeff a : ℂ)) atTop
      (𝓝 ((∫ q, moment q ∂productUnif V (d + 1)) / (factorialProduct : ℂ)))

/-- t.mass.graph/limit, L6401–L6405 and L6493–L6497. Use `RotorFreeCoefficients.Stmt` for
the convergent free coefficients and their factorial bounds. The majorant is uniform on
compact field sets (L6495).
The integral is legitimate by `RotorTransformAnalytic.Stmt`. Pointwise atTop on
cutoff arrays is cofinal with the condition that every site cutoff tends to infinity
and also defines the limit on the empty graph. -/
def RotorTransformConvergence.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (V : Type) [Fintype V] (g : SpinGraph V), g.Ferromagnetic →
    TendstoLocallyUniformly
      (fun (N : V → ℕ) z => aeval z (g.deformation (d := d) N 0 1))
      (g.transform (d := d)) atTop

/-- t.mass.graph/limit, L6401–L6406 and L6493–L6498. Derive stability using
`RotorPolynomialStability.Stmt`, `RotorTransformConvergence.Stmt`,
`RotorTransformAnalytic.Stmt` and `Bg.HurwitzTube.Stmt`. The positive denominator
comes from the integral at zero. -/
def RotorTransformLimit.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (g : SpinGraph V),
    g.Ferromagnetic →
    TendstoLocallyUniformly
      (fun (N : V → ℕ) z => aeval z (g.deformation (d := d) N 0 1))
      (g.transform (d := d)) atTop ∧
    RotorStable (g.transform (d := d)) ∧ RotorStable (g.normalizedTransform (d := d))

/-- t.mass.graph, L6400–L6407, assembled from its three parts. The normalization
identity connects the limit at L6406 with the explicit Gibbs law. -/
def RotorGraph.Stmt : Prop :=
  RotorPolynomialStability.Stmt ∧ RotorTransformLimit.Stmt ∧
    (RotorStableAxis.Stmt ∧ RotorAxisStable.Stmt) ∧ RotorTransformNormalization.Stmt

end SigmaModel
