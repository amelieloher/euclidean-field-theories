module

public import SigmaModel.Statements.Bg.Kernels.PlaneFourier
public import SigmaModel.Statements.Bg.Kernels.TorusFourier
public import SigmaModel.Statements.Bg.Kernels.Periodization
public import SigmaModel.Statements.Bg.Lattice.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# b.poisson

`e.loc.det` at L3134–L3136 needs rectangular sampling of a continuous periodic
symbol and decay for a symbol of order two at its sole singular point on the torus.
The inverse sampling formula also gives the translates of a smooth Fourier annulus
at L2578. See the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Fourier/Poisson.lean`,
`Phi44.Proofs.torusPoissonSummation` (four equal periods).

-/

@[expose] public section

open scoped BigOperators ContDiff

namespace SigmaModel.Bg

/-- With the signs of `planeCoeff` and `rectWave`, each sample coefficient is the
absolutely convergent sum over the corresponding residue class. Absolute summability
comes from the annular estimate at L3136, or from smoothness of each annulus at L2578. -/
def Poisson.Stmt : Prop :=
  ∀ (f : (Fin 2 → ℝ) → ℂ), Continuous f →
    (∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) →
    Summable (fun z => ‖planeCoeff f z‖) →
    ∀ (t w : ℕ) [NeZero t] [NeZero w] (x : Site t w),
      Summable (fun z : {z : Lattice // reduceSite t w z = x} => ‖planeCoeff f z‖) ∧
      ((t : ℂ) * (w : ℂ))⁻¹ *
        (∑ k : Site t w, f (torusMomentum k) * star (rectWave k x)) =
          ∑' z : {z : Lattice // reduceSite t w z = x}, planeCoeff f z

/-- The coefficient and alias constants depend only on the common derivative bound
through order six, and the alias constant also on the lower aspect ratio.
L3136 supplies the derivative bound away from the zero mode and the extension at zero.
The normalized error multiplied by area is (O(w^{-2})) on bounded aspect ratios. -/
def PoissonOrderTwo.Stmt : Prop :=
  ∀ (B r₀ : ℝ), 0 < B → 0 < r₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : (Fin 2 → ℝ) → ℂ), Continuous f → f 0 = 0 →
        (∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) →
        ContDiffOn ℝ 6 f {p | ∃ i, ∀ k : ℤ, p i ≠ 2 * Real.pi * (k : ℝ)} →
        (∀ j ≤ 6, ∀ p : Fin 2 → ℝ, p ≠ 0 → (∀ i, |p i| ≤ Real.pi) →
          ‖iteratedFDeriv ℝ j f p‖ ≤ B * ‖p‖ ^ ((2 : ℤ) - (j : ℤ))) →
        (∀ z, ‖planeCoeff f z‖ ≤ C / (1 + latticeRadius z) ^ 4) ∧
        Summable (fun z => ‖planeCoeff f z‖) ∧
        ∀ (t w : ℕ) [NeZero t] [NeZero w], r₀ * (w : ℝ) ≤ t →
          ‖((t : ℂ) * (w : ℂ))⁻¹ * (∑ k : Site t w, f (torusMomentum k)) -
            planeCoeff f 0‖ ≤ C / (w : ℝ) ^ 4

/-- Rescaled Fourier estimate for one cutoff, used with the differentiated Green
multiplier in L2578 and with the order-two log symbol in L3136. The constant
depends only on the number of derivatives. The derivative bound includes order zero.
The estimate supplies absolute summability for the Poisson formula. -/
def FourierAnnulus.Stmt : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (a B : ℝ), 0 < a → a ≤ 1 → 0 ≤ B →
    ∀ f : (Fin 2 → ℝ) → ℂ, ContDiff ℝ N f →
      (∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 2 * a < ‖p‖ → f p = 0) →
      (∀ j ≤ N, ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
        ‖iteratedFDeriv ℝ j f p‖ ≤ B * a ^ ((k : ℤ) - 2 - (j : ℤ))) →
      (∀ z, ‖planeCoeff f z‖ ≤ C * B * a ^ k / (1 + a * latticeRadius z) ^ N) ∧
      Summable (fun z => ‖planeCoeff f z‖)

end SigmaModel.Bg
