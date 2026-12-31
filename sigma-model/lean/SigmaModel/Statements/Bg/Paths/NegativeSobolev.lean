module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import SigmaModel.Statements.Bg.Paths.Basic

/-!
# b.negative-sobolev

p.field.rate/sobolev, u.s1719.sobolev-bound and u.s1719.limit-path use the
square-average cancellation in L8280–L8297 and the Fourier cutoff in L8299.
The scalar Fourier basis is Mathlib's `UnitAddTorus.mFourierBasis`. Translation
and rescaling identify the square, with normalised measure, with this torus.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace SigmaModel.Bg

/-- The weighted Fourier embedding of complex vector-valued L², for any
nonnegative negative-norm exponent. At exponent zero it preserves the (L²)
norm. The coefficient identity uses any representative of the input. -/
def PeriodicFourier.Stmt : Prop :=
  ∀ (n : ℕ) (a : Amb 2) (L s : ℝ), 0 < L → 0 ≤ s →
    let μ := fourierSquareMeasure a L
    ∃ F : Lp (EuclideanSpace ℂ (Fin n)) 2 μ →L[ℂ] FourierSpace n,
      ‖F‖ ≤ 1 ∧ (s = 0 → ∀ u, ‖F u‖ = ‖u‖) ∧
      ∀ g (hg : MemLp g 2 μ) k, F (hg.toLp g) k = weightedSquareCoeff a L s g k

/-- Dual Poincaré followed by interpolation (L8289–L8293). The scalar constant
depends only on the exponent, with the Fourier units and measure of Basic.lean.
The two successive dyadic averages in L8293 have equal integrals on each
parent; their difference therefore supplies the cancellation premise. -/
def DyadicNegativeSobolev.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (a : Amb 2) (L : ℝ), 0 < L → ∀ (l : ℕ)
      (g : Amb 2 → EuclideanSpace ℂ (Fin n)) (hg : MemLp g 2 (fourierSquareMeasure a L)),
      (∀ i : Fin 2 → Fin (2 ^ l), ∫ x in dyadicCell a L l i, g x = 0) →
      ∃ z : FourierSpace n, (∀ k, z k = weightedSquareCoeff a L s g k) ∧
        ‖z‖ ≤ C * (2 : ℝ) ^ (-s * l) * ‖hg.toLp g‖

/-- Countability of integer modes and density of finite support give a separable
state space. The separability instance is proved
using the Hilbert basis for vector-valued ℓ². The path law also uses completeness. -/
def FourierSpaceSeparable.Stmt : Prop :=
  ∀ n : ℕ, TopologicalSpace.SeparableSpace (FourierSpace n)

/-- Weaken the negative norm and retain the Fourier tail above radius Λ.
The inequality is L8299 with `eps - alpha ≥ alpha`. The multiplier norm has
constant one, uniformly in the number of components. -/
def FourierTail.Stmt : Prop :=
  ∀ (n : ℕ) (α ε Λ : ℝ), α ≤ ε → 1 ≤ Λ →
    ∃ J : FourierSpace n →L[ℂ] FourierSpace n,
      ‖J‖ ≤ 1 ∧
      (∀ z k, J z k = (1 + modeSq k) ^ ((α - ε) / 2) • z k) ∧
      ∀ I : Finset (Fin 2 → ℤ), (∀ k, k ∈ I ↔ modeSq k ≤ Λ ^ 2) →
        ∀ z : FourierSpace n, ‖J z - retainFourierModes n I (J z)‖ ≤ Λ ^ (α - ε) * ‖z‖

/-- The retained modes in L8299 are a finite disc, with a universal bound on its
cardinality. For the cutoff modes the derivative constant is for the fixed
square and cutoff (and on the maximum derivative order, ten here).
Real and imaginary parts give real tests for l.field.coupling. -/
def CutoffFourierModes.Stmt : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ →
    ∃ I : Finset (Fin 2 → ℤ), (∀ k, k ∈ I ↔ modeSq k ≤ Λ ^ 2) ∧ (I.card : ℝ) ≤ C * Λ ^ 2) ∧
  ∀ (a : Amb 2) (L : ℝ), 0 < L → ∀ χ : Amb 2 → ℝ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : ℝ), 1 ≤ Λ → ∀ k : Fin 2 → ℤ, modeSq k ≤ Λ ^ 2 →
      ∀ (j : ℕ), j ≤ 10 → ∀ x : Amb 2,
        ‖iteratedFDeriv ℝ j (fun y => χ y * (squareMode a L k y).re) x‖ ≤ C * Λ ^ 10 ∧
        ‖iteratedFDeriv ℝ j (fun y => χ y * (squareMode a L k y).im) x‖ ≤ C * Λ ^ 10

end SigmaModel.Bg
