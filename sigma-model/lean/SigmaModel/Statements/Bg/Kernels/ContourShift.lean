module

public import SigmaModel.Statements.Bg.Kernels.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# b.contour-shift

Users are `p.obs.scalar/symbol`, `/pred`, and `/edges` (L825–L871),
`l.obs.isometry/lift` and `/maps` (L970–L1011), and the inclined observation
(L6683–L6697, L6720–L6727). They supply bounded holomorphy on a common strip and
coordinate period matching by reindexing, with fine phases included for each digit.
The same statements apply entrywise to symbols. The coefficient bound has constant one.
The weighted sum constant depends only on the two rates `a, b`.

For Cauchy bounds on coordinate slices use Mathlib's
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`.
For the rectangle identity use `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`.
A dimension-four reference is in the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Contour.lean`,
`Phi44.Proofs.contourShiftPeriodic`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace SigmaModel.Bg

/-- Shift either contour by a vector strictly inside the strip and retain the plane coefficient.
The complex phase uses the shifted momentum, including its imaginary part. -/
def ContourShift.Stmt : Prop :=
  ∀ (a B : ℝ), 0 < a → 0 ≤ B → ∀ f : (Fin 2 → ℂ) → ℂ, StripSymbol a B f →
    ∀ (x : Lattice) (v : Fin 2 → ℝ), (∀ μ, |v μ| < a) →
      let p := fun (u : Fin 2 → ℝ) μ => ((2 * Real.pi * u μ : ℝ) : ℂ) + v μ * Complex.I
      let g := fun u => f (p u) * latticeWave (-p u) x
      IntegrableOn g unitMomentumCube ∧
      planeCoeff (fun q => f (fun μ => (q μ : ℂ))) x = ∫ u in unitMomentumCube, g u

/-- An exponential coefficient bound and a weighted absolute sum at any smaller rate.
`B` is the given strip bound and `C` depends only on `a, b`. -/
def StripCoefficientDecay.Stmt : Prop :=
  ∀ (a b : ℝ), 0 ≤ b → b < a → ∃ C : ℝ, 0 < C ∧
    ∀ (B : ℝ), 0 ≤ B → ∀ f : (Fin 2 → ℂ) → ℂ, StripSymbol a B f →
      let K := planeCoeff (fun q => f (fun μ => (q μ : ℂ)))
      let size := fun x : Lattice => ∑ μ, |(x μ : ℝ)|
      (∀ x (t : ℝ), 0 ≤ t → t < a → ‖K x‖ ≤ B * Real.exp (-t * size x)) ∧
      Summable (fun x => Real.exp (b * size x) * ‖K x‖) ∧
      (∑' x, Real.exp (b * size x) * ‖K x‖) ≤ C * B

/-- Cauchy bounds and Taylor remainders along every direction, uniformly on a smaller strip.
The norm of `v` is the maximum norm. -/
def StripCauchy.Stmt : Prop :=
  ∀ (a a' B : ℝ), a' < a → 0 ≤ B → ∀ f : (Fin 2 → ℂ) → ℂ,
    DifferentiableOn ℂ f (momentumStrip a) → (∀ p ∈ momentumStrip a, ‖f p‖ ≤ B) →
      ∀ p ∈ momentumStrip a', ∀ v : Fin 2 → ℂ,
        let slice := fun t : ℂ => f (p + t • v)
        (∀ j : ℕ, ‖iteratedDeriv j slice 0‖ ≤ j.factorial * B * (‖v‖ / (a - a')) ^ j) ∧
        (‖v‖ ≤ (a - a') / 2 → ∀ k : ℕ,
          ‖f (p + v) - ∑ j ∈ Finset.range k, (j.factorial : ℂ)⁻¹ * iteratedDeriv j slice 0‖ ≤
            2 * B * (‖v‖ / (a - a')) ^ k)

end SigmaModel.Bg
