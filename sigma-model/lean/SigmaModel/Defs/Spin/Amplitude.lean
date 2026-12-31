module

public import SigmaModel.Statements.Main
public import SigmaModel.Defs.Obs.Free
public import Mathlib.Data.Finsupp.Basic

/-!
# Amplitudes and the planar minus-one norm

x.s89.exponents (L3376–L3381), x.s89.minus-norm (L3647–L3650), u.s89.planar-sum
(L3785–L3794). The Fourier integrals use the unit cube and the rescaled momentum in
`Bg.PlaneFourier`. Statements using these integrals supply integrability.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

/-- The eigenvalue in L3378. -/
def spinEigenvalue (n l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ) + n - 2)

/-- The exponent of the amplitude, p_l/2. -/
def spinNu (n l : ℕ) : ℝ := harmonicExponent n l / 2

/-- S_{k,j}^l from L3378. The arguments are B_k and B_j. -/
def spinAmplitude (n l : ℕ) (Bₖ Bⱼ : ℝ) : ℝ := (Bⱼ / Bₖ) ^ spinNu n l

/-- Fourier transform of a finitely supported planar array, with the negative sign. -/
def spinFourier (c : Lattice →₀ ℂ) (p : Fin 2 → ℝ) : ℂ :=
  c.sum fun x a => a * Bg.latticeWave (fun μ => -(p μ : ℂ)) x

/-- The planar reciprocal-form integrand in unit-cube coordinates. -/
def spinFourierEnergy (K : (Fin 2 → ℝ) → ℝ) (F : (Fin 2 → ℝ) → ℂ)
    (u : Fin 2 → ℝ) : ℝ :=
  let p := fun μ => 2 * Real.pi * u μ
  ‖F p‖ ^ 2 / K p

/-- The square of the norm in L3649. -/
def spinMinusSq (c : Lattice →₀ ℂ) : ℝ :=
  ∫ u in Bg.unitMomentumCube, spinFourierEnergy latticeSymbol (spinFourier c) u

end

end SigmaModel
