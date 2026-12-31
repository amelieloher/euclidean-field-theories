module

public import SigmaModel.Statements.Drift.Microscopic
public import SigmaModel.Statements.Drift.Scales

/-!
# u.s67.scales and l.drift.coefficients, L2447–2497 and L2612–2627

The arrays of coefficients are supplied by the fixed-period expansions.
The microscopic coefficients are the actual Gaussian moments `driftMicroA`
and `driftMicroB`. Their integrability is part of `DriftMicroscopicDensity`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- u.s67.scales, L2486–2491. `Z` is the log partition function;
`a` and `b` are the coefficients before applying the two-period
subtraction. The hypothesis about the integrated error is the corrected statement. -/
def DriftPeriodRecursion.Stmt : Prop :=
  ∀ (d L : ℕ) (α ζ : ℕ → ℝ) (Z : ℕ → ℕ → ℝ → ℝ)
    (a b : ℕ → ℕ → ℝ) (E c : ℝ), 1 ≤ d → 2 ≤ L → 0 ≤ E → 0 < c →
    (∀ i s, 3 ≤ s → ∃ cₛ, DriftExpansion (Z i s)
      (d * ((s : ℝ) ^ 2 - 1) / 2) cₛ (a i s) (b i s)) →
    (∀ i, ∃ ℓ f₁ f₂ : ℝ, ∀ s : ℕ, 3 ≤ s →
      ∃ cₛ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ E * Real.exp (-c * s) ∧
        DriftExpansion
          (fun t => Z i (L * s) t - Z (i + 1) s (t / driftCoupling (α i) (ζ i) t))
          ((s : ℝ) ^ 2 * ℓ) cₛ ((s : ℝ) ^ 2 * f₁ + e₁) ((s : ℝ) ^ 2 * f₂ + e₂)) →
    let A := fun i => driftTwoPeriods (a i)
    let B := fun i => driftTwoPeriods (b i)
    let d₀ := (3 : ℝ) * d / 2
    ∀ i s, 3 ≤ s →
      |A i (L * s) - A (i + 1) s - d₀ * α i| +
        |B i (L * s) - B (i + 1) s + α i * A (i + 1) s -
          d₀ * (ζ i - α i ^ 2 / 2)| ≤ 5 * E * Real.exp (-c * s)

/-- u.s67.scales, L2492–2497. `A` and `B` are already subtracted.
A polynomial growth envelope permits absorption of the mixed error. -/
def DriftScaleSums.Stmt : Prop :=
  ∀ (d L : ℕ) (D E c K : ℝ) (p : ℕ),
    1 ≤ d → 2 ≤ L → 0 ≤ D → 0 ≤ E → 0 < c → 0 ≤ K →
    ∃ C : ℝ, 0 < C ∧
      ∀ (α ζ : ℕ → ℝ) (A B : ℕ → ℕ → ℝ),
        (∀ i, |α i| ≤ D) →
        (∀ i s, 3 ≤ s → |A i s| + |B i s| ≤ K * (s : ℝ) ^ p) →
        (∀ i s, 3 ≤ s →
          let d₀ := (3 : ℝ) * d / 2
          |A i (L * s) - A (i + 1) s - d₀ * α i| +
            |B i (L * s) - B (i + 1) s + α i * A (i + 1) s -
              d₀ * (ζ i - α i ^ 2 / 2)| ≤ E * Real.exp (-c * s)) →
        ∀ m ≥ 3, ∀ k : ℕ,
          let d₀ := (3 : ℝ) * d / 2
          let V := fun i s => driftSecondCoefficient d₀ (A i s) (B i s)
          |d₀ * (∑ i ∈ Finset.range k, α i) - A 0 (m * L ^ k)| +
            |d₀ * (∑ i ∈ Finset.range k, ζ i) - V 0 (m * L ^ k)| ≤
              C * (m : ℝ) ^ (2 * p)

/-- l.drift.coefficients, L2612–2625. The two microscopic logarithms use
`Bg.TorusGreenDiagonal`, `Bg.GreenEnergyAsymptotics` and
`DriftCircleSubtraction`. -/
def DriftMicroscopicSlopes.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (s : ℕ) [NeZero s] [NeZero (2 * s)], 3 ≤ s →
      let d₀ := (3 : ℝ) * d / 2
      let a₀ := ((d : ℝ) - 1) / (2 * Real.pi)
      let A := 4 * driftMicroA d s - driftMicroA d (2 * s)
      let B := 4 * driftMicroB d s - driftMicroB d (2 * s)
      |A + d₀ * a₀ * Real.log s| +
        |driftSecondCoefficient d₀ A B + d₀ * (a₀ / (2 * Real.pi)) * Real.log s| ≤ C

/-- l.drift.coefficients, L2447–2453 and L2627. The partial sums from
`DriftScaleSums` and the microscopic logarithms give the Cesàro limits.
The consecutive difference estimate is from `DriftMapContraction`. -/
def DriftCoefficients.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L →
    ∀ (α ζ : ℕ → ℝ) (C ρ E : ℝ), 0 ≤ C → 0 < ρ → ρ < 1 → 0 ≤ E →
      (∀ i, |α (i + 1) - α i| + |ζ (i + 1) - ζ i| ≤ C * ρ ^ i) →
      (∀ k : ℕ,
        |(∑ i ∈ Finset.range k, α i) + k * stiffGamma n L| +
          |(∑ i ∈ Finset.range k, ζ i) + k * (stiffGamma n L / (2 * Real.pi))| ≤ E) →
      HasDriftRate n L α ζ (C / (1 - ρ)) ρ

/-- p.drift.map, L2422. A geometric bound on consecutive differences
implies convergence of both coefficients at the same rate. -/
def DriftCoefficientConvergence.Stmt : Prop :=
  ∀ (α ζ : ℕ → ℝ) (C ρ : ℝ), 0 ≤ C → 0 < ρ → ρ < 1 →
    (∀ i, |α (i + 1) - α i| + |ζ (i + 1) - ζ i| ≤ C * ρ ^ i) →
    ∃ A B : ℝ, Tendsto α atTop (𝓝 A) ∧ Tendsto ζ atTop (𝓝 B) ∧
      ∀ i, |α i - A| + |ζ i - B| ≤ C / (1 - ρ) * ρ ^ i

/-- l.drift.coefficients, L2632–2633. The offset is an absolutely convergent
series in log-length units, with a geometric tail. -/
def DriftOffsetLimit.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → ∀ (α ζ : ℕ → ℝ) (C ρ : ℝ), HasDriftRate n L α ζ C ρ →
    let a := ((n : ℝ) - 2) / (2 * Real.pi)
    let e := fun i => (α i + stiffGamma n L) / a
    Summable (fun i => |e i|) ∧
      ∀ j, |(∑' i, e i) - ∑ i ∈ Finset.range j, e i| ≤ C / (a * (1 - ρ)) * ρ ^ j

end SigmaModel
