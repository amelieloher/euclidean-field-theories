module

public import KPZ.Defs.Measurements
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The two exact spread identities at fixed cutoff and period. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 6.1, The spread as a difference of values.
For 0 < d ≤ 1, 1 ≤ l and v > 0, the spread is one plus the mean change of the
smoothed height from time 1 to 2 divided by log 2, or equivalently one plus the mean
smoothing-time integral of the squared gradient divided by 2 log 2. In particular
the spread is at least one. The relevant integrabilities are included. -/
def SpreadEqSmoothedHeightDifference.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 0 < v → 1 ≤ l → l < ⊤ →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    let ΔF := fun h : Height => smoothedHeight 2 h 0 - smoothedHeight 1 h 0
    let G := fun h : Height => fun s : ℝ => ‖gradient (smoothedHeight s h) 0‖ ^ 2
    let B := fun s (h : Height) => ∫ y, ‖y‖ ^ 2 / (2*s) ∂maximiser s h 0
    (∀ s ∈ Set.Icc (1 : ℝ) 2,
      (∀ᵐ h : Height ∂μ, Integrable (fun y : Plane => ‖y‖ ^ 2 / (2*s)) (maximiser s h 0)) ∧
        Integrable (B s) μ) ∧
    IntervalIntegrable (fun s => (∫ h, B s h ∂μ) / s) volume 1 2 ∧
    Integrable ΔF μ ∧ (∀ s ∈ Set.Icc (1 : ℝ) 2, Integrable (fun h => G h s) μ) ∧
    IntervalIntegrable (fun s => ∫ h, G h s ∂μ) volume 1 2 ∧
    spread μ = 1 + (∫ h, ΔF h ∂μ) / Real.log 2 ∧
    spread μ = 1 + (∫ s in (1 : ℝ)..2, ∫ h, G h s ∂μ) / (2 * Real.log 2) ∧
    1 ≤ spread μ

end KPZ
