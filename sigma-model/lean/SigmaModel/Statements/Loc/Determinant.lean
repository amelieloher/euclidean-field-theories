module

public import SigmaModel.Defs.Loc.Determinant
public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
public import SigmaModel.Statements.Bg.Lattice.TorusGreen
public import SigmaModel.Statements.Bg.Kernels.KernelSymbol

/-! e.loc.det, e.loc.det/bounded and u.s89.free-moment (L3115-L3119, L3134-L3150,
L3164-L3174, L3191-L3198). -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- Convergence and local (C^2) regularity of the aspect series (L3115-L3119,
L3147, L3216). The differentiated series converge uniformly on positive compact intervals. -/
def LocShapeSeries.Stmt : Prop :=
  (∀ r : ℝ, 0 < r → Summable (locShapeTerm r)) ∧
    ContDiffOn ℝ 2 locRectShape (Set.Ioi 0)

/-- Laplacian part of L3138-L3150. The longitudinal product is evaluated at each transverse
momentum, the zero product uses roots of unity, and `Bg.Trapezoid.Stmt` supplies the endpoint
correction. The log is integrable because the symbol is quadratic at zero. -/
def LocLaplaceLogDet.Stmt : Prop :=
  ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∃ C : ℝ, 0 < C ∧
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → LocAspect r₀ r₁ t w →
      |locReducedLog laplaceForm t w - (t : ℝ) * w * locAverageLog laplaceForm -
        2 * Real.log t - locRectShape ((t : ℝ) / w)| ≤ C / (w : ℝ) ^ 2

/-- Symbol correction of L3136. Use the analytic symbol from `Bg.KernelSymbol.Stmt`
and the annular Poisson estimate `Bg.PoissonOrderTwo.Stmt`.
The log of the symbol is integrable by ellipticity. -/
def LocLogDetCorrection.Stmt : Prop :=
  ∀ F : FormClass, ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∃ C : ℝ, 0 < C ∧
    ∀ κ, IsForm F κ →
      IntegrableOn (fun p : Fin 2 → ℝ => Real.log (formSymbol κ p))
        (Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)) ∧
      ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → LocAspect r₀ r₁ t w →
        |locReducedLog κ t w - locReducedLog laplaceForm t w -
          (t : ℝ) * w * (locAverageLog κ - locAverageLog laplaceForm)| ≤ C / (w : ℝ) ^ 2

/-- The shape series and the aspect-uniform determinant expansion (L3134-L3150).
The ellipticity in `IsForm` controls the logarithmic singularity. The input for the correction
to the Laplacian is `Bg.KernelSymbol.Stmt`. The zero mode is omitted on the Fourier side. -/
def LocLogDet.Stmt : Prop :=
  (∀ r : ℝ, 0 < r → Summable (locShapeTerm r)) ∧
  ∀ F : FormClass, ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ κ, IsForm F κ →
    IntegrableOn (fun p : Fin 2 → ℝ => Real.log (formSymbol κ p))
      (Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)) ∧
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → LocAspect r₀ r₁ t w →
      |locReducedLog κ t w - (t : ℝ) * w * locAverageLog κ -
        2 * Real.log t - locRectShape ((t : ℝ) / w)| ≤ C / (w : ℝ) ^ 2

/-- Cofactor identity and pinned covariance bounds (L3164-L3168, L3174).
`IsForm` supplies absolute convergence of the folded kernel, positive nonconstant Fourier modes
and comparison to `Bg.TorusGreenDiagonal.Stmt`. Use `Bg.PinnedGaussianFourier.Stmt` for the
generic cofactor and pinned inverse formula. -/
def LocPinnedCovariance.Stmt : Prop :=
  ∀ F : FormClass, ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ κ, IsForm F κ →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → LocAspect r₀ r₁ t w →
      let K := locPinnedMatrix κ t w
      K.PosDef ∧ K.det = Real.exp (locReducedLog κ t w) / ((t : ℝ) * w) ∧
      (∀ x, (K⁻¹) x x ≤ C * Real.log (2 * w)) ∧
      (K⁻¹).trace ≤ C * (t : ℝ) * w * Real.log (2 * w)

end SigmaModel
