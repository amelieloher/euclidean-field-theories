module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import SigmaModel.Defs.Spins

/-!
# b.negative-sobolev, b.bessel-local

Coordinates for the square norms in L8245–L8249 and L8280–L8313.
The square has lower corner `a` and side `L > 0`; Fourier coefficients use its
normalised Lebesgue measure. The choice of frequency units is absorbed in the
constants for the fixed square.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.Bg

/-- The half-open dyadic subsquare indexed by `i` at generation `l`. -/
def dyadicCell (a : Amb 2) (L : ℝ) (l : ℕ) (i : Fin 2 → Fin (2 ^ l)) : Set (Amb 2) :=
  {x | ∀ j, a j + L * (i j : ℕ) / (2 ^ l : ℝ) ≤ x j ∧
    x j < a j + L * ((i j : ℕ) + 1) / (2 ^ l : ℝ)}

/-- The half-open square used for integration. -/
def fourierSquare (a : Amb 2) (L : ℝ) : Set (Amb 2) :=
  dyadicCell a L 0 (fun _ => 0)

/-- The open square used for support conditions. -/
def fourierSquareInterior (a : Amb 2) (L : ℝ) : Set (Amb 2) :=
  {x | ∀ j, a j < x j ∧ x j < a j + L}

/-- Normalised Lebesgue measure restricted to the square. -/
noncomputable def fourierSquareMeasure (a : Amb 2) (L : ℝ) : Measure (Amb 2) :=
  ENNReal.ofReal ((L ^ 2)⁻¹) • volume.restrict (fourierSquare a L)

/-- The squared length of an integer mode. -/
def modeSq (k : Fin 2 → ℤ) : ℝ :=
  ∑ j, (k j : ℝ) ^ 2

/-- The exponential of frequency `k` on the square, extended periodically. -/
noncomputable def squareMode (a : Amb 2) (L : ℝ) (k : Fin 2 → ℤ) (x : Amb 2) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi / L * ∑ j, (k j : ℝ) * (x j - a j) : ℝ) : ℂ))

/-- The multiplier on coefficients in the `H^{-s}` norm. -/
noncomputable def negativeWeight (s : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  (1 + modeSq k) ^ (-s / 2)

/-- Weighted coefficients of vector-valued negative Sobolev distributions. -/
abbrev FourierSpace (n : ℕ) : Type :=
  lp (fun _ : Fin 2 → ℤ => EuclideanSpace ℂ (Fin n)) 2

/-- The continuous linear map retaining a finite set of weighted modes. -/
noncomputable def retainFourierModes (n : ℕ) (I : Finset (Fin 2 → ℤ)) :
    FourierSpace n →L[ℂ] FourierSpace n :=
  ∑ k ∈ I, (lp.singleContinuousLinearMap ℂ _ 2 k).comp (lp.evalCLM ℂ _ 2 k)

/-- The coefficient of an `L²` function, including the negative Sobolev weight. -/
noncomputable def weightedSquareCoeff {n : ℕ} (a : Amb 2) (L s : ℝ)
    (g : Amb 2 → EuclideanSpace ℂ (Fin n)) (k : Fin 2 → ℤ) : EuclideanSpace ℂ (Fin n) :=
  negativeWeight s k • ∫ x, squareMode a L (-k) x • g x ∂fourierSquareMeasure a L

end SigmaModel.Bg
