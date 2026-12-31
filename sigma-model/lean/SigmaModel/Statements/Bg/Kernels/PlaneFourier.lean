module

public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# b.torus-fourier, plane symbols

Users are `p.obs.scalar/pred`, `/edges`, `l.obs.isometry/lift`, and `l.count.incline`
(L861, L871, L970–L973, L6697). They supply continuity and real periodicity
from strip holomorphy and alias reindexing, and absolute summability from
`b.contour-shift`. L3136 supplies absolute summability by annular estimates. The real momentum
convention also agrees with `x.s89.minus-norm` at L3647–L3650.
The normalization agrees with Mathlib's unit-torus Fourier coefficients after rescaling.
Use `UnitAddTorus.mFourierCoeff_eq_integral` and
`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`.
A dimension-four reference for the rescaling is in the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Fourier/Poisson.lean`,
`Phi44.Proofs.torusPoissonSummation`.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg

/-- The summable plane coefficients recover a continuous periodic symbol everywhere. -/
def PlaneFourier.Stmt : Prop :=
  ∀ f : (Fin 2 → ℝ) → ℂ, Continuous f →
    (∀ μ p, f (Function.update p μ (p μ + 2 * Real.pi)) = f p) →
    (∀ x : Lattice, IntegrableOn (fun u : Fin 2 → ℝ =>
      f (fun μ => 2 * Real.pi * u μ) *
        latticeWave (fun μ => -((2 * Real.pi * u μ : ℝ) : ℂ)) x) unitMomentumCube) ∧
    (Summable (fun x => ‖planeCoeff f x‖) →
      ∀ p, HasSum (fun x => planeCoeff f x * latticeWave (fun μ => (p μ : ℂ)) x) (f p))

end SigmaModel.Bg
