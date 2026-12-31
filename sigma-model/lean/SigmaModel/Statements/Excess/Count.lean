module

public import SigmaModel.Defs.Scales
public import SigmaModel.Statements.Excess.Spectral
public import SigmaModel.Statements.Excess.Limits

/-! t.count.trace (L7220–L7278), including /width and /doubling. -/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- Limit bound on the normalized excited count, L7231–L7236. Inputs:
`CountCompactness.Stmt`, `CountShape.Stmt` and `CountSlopeDecay.Stmt`.
The iteration stops with the uniform area bound on [2*s₀,4*s₀]. -/
def CountRemainderBound.Stmt : Prop :=
  ∀ (s₀ C A δ : ℝ), 0 < s₀ → 0 < C → 0 < A → 0 < δ → δ < 1 →
    ∃ B : ℝ, 0 < B ∧
      ∀ (U : Filter ℝ) (h : ℝ → ℕ) (g : ℝ → ℝ → ℕ → ℝ) (G : ℝ → ℝ → ℝ),
        CountLimit U h g s₀ C G → CountLimitShape s₀ C G →
        (∀ X ≥ 2 * s₀, countSlope s₀ G X ≤ A * X ^ (-δ)) →
        ∀ X Y : ℝ, 4 * s₀ ≤ X → X ≤ Y →
          countRemainder s₀ G X Y ≤ B * Y * X ^ (-δ)

/-- Uniform estimate before using the cylinder gap, L7236–L7239.
Inputs: `CountCompactness.Stmt`, `CountNormLimit.Stmt`, `CountRemainderBound.Stmt`.
The width window is compact after rescaling and may vary with temperature. -/
def CountWidthWindow.Stmt : Prop :=
  ∀ (h : ℝ → ℕ) (s : ℝ → ℝ → ℕ → ℝ) (s₀ B δ : ℝ),
    0 < s₀ → 0 < B → 0 < δ → δ < 1 → Tendsto h atTop atTop →
    (∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop →
      ∃ G : ℝ → ℝ → ℝ,
        (∀ X > s₀, ∀ Y > s₀,
          CountConvergesAt U h (fun β t w => Real.log (1 + s β t w)) X Y
            (countRemainder s₀ G X Y)) ∧
        ∀ X Y : ℝ, 4 * s₀ ≤ X → X ≤ Y →
          countRemainder s₀ G X Y ≤ B * Y * X ^ (-δ)) →
    ∃ A : ℝ, 0 < A ∧ ∀ K ≥ 16 * s₀, 1 ≤ K →
      ∀ᶠ β in atTop, ∀ w : ℕ, 8 ≤ w → K * h β ≤ w → (w : ℝ) ≤ 2 * K * h β →
        Real.log (1 + s β ((w : ℝ) / 4) w) ≤ A * K ^ (1 - δ)

/-- The ratio after the cylinder gap is used, L7241–L7247. The side b is the even
dyadic multiple supplied by the cylinder input. Use `CountWidthWindow.Stmt` and choose
K after the uniform gap, the coefficient and the exponent. -/
def CountWidthSeed.Stmt : Prop :=
  ∀ (A δ c : ℝ), 0 < A → 0 < δ → δ < 1 → 0 < c →
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ K ≥ K₀, ∀ (n : ℕ) (β : ℝ) (h b : ℕ), 0 < h → 8 ≤ b →
      Even b → K * h ≤ b → (b : ℝ) ≤ 2 * K * h →
      ∀ D : CountSpectrum n β b,
        (∀ i, i ≠ D.top → D.weight i ≤ Real.exp (-(c / h))) →
        Real.log (1 + D.excited ((b : ℝ) / 4)) ≤ A * K ^ (1 - δ) →
        2 * Real.log (1 + D.excited ((b : ℝ) / 2)) -
          Real.log (1 + D.excited b) ≤ 1 / 100

/-- Time doubling and propagation to all nearby integer widths, L7249–L7268.
Inputs: the spectral sums of `CountSpectrum` and the comparisons of
`CountRealTime.Stmt` and `LocRectanglePressure.Stmt`. The backward
secant suffices for the estimate at width v. -/
def CountDoublingStep.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (β p : ℝ) (D : CountFamily n), 0 < β → IsPressure n β p →
    CountMesh (D.g (fun _ => p) β) →
    let F := fun t w => D.g (fun _ => p) β t w + t * w * p
    let J := D.ratio β
    ∀ b : ℕ, 8 ≤ b → Even b → J ((b : ℝ) / 2) b ≤ 1 / 100 →
      (∀ v : ℕ, b ≤ v → v ≤ 2 * b →
        0 ≤ J ((b : ℝ) / 2) v ∧
        J ((b : ℝ) / 2) v ≤ 3 * J ((b : ℝ) / 2) b ∧
        D.s β ((b : ℝ) / 2) v ≤ Real.exp (3 * J ((b : ℝ) / 2) b) - 1) ∧
      J b (2 * b) ≤ 36 * (J ((b : ℝ) / 2) b) ^ 2 ∧
      4 * F b b - F (2 * b) (2 * b) ≤ 44 * (J ((b : ℝ) / 2) b) ^ 2

/-- Dyadic iteration, pressure telescoping, and interpolation of integer widths,
L7269–L7277. Inputs: `CountDoublingStep.Stmt`, `CountRealTime.Stmt`, monotonicity and the
joint pressure limit `IsPressure`. Constants are absolute. -/
def CountDoubling.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ n : ℕ, 3 ≤ n → ∀ (β p : ℝ) (D : CountFamily n), 0 < β → IsPressure n β p →
    CountMesh (D.g (fun _ => p) β) →
    ∀ (b : ℕ), 8 ≤ b → Even b → D.ratio β ((b : ℝ) / 2) b ≤ 1 / 100 →
      ∀ (w : ℕ) [NeZero w], b ≤ w →
        let error := excess n β p w w + D.s β (((w + 1) / 2 : ℕ) : ℝ) w
        0 ≤ error ∧ error ≤ C * Real.exp (-(c * w / b))

/-- The chosen initial width, L7236–L7247. Inputs: `CountSpectra.Stmt`, `CountRealTime.Stmt`,
`LocPressureExists.Stmt`, `CountSlope.Stmt`, `CountRemainderBound.Stmt`, `CountWidthWindow.Stmt`,
`CountWidthSeed.Stmt`, `MassCylinder.Stmt` (the cylinder gap) and comparability of h with rBeta.
Choose K before the temperature threshold.
At the two integer trace times the ratio is independent of the chosen eigenbasis. -/
def CountInitialWidth.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ B β₀ : ℝ, 0 < B ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ D : CountFamily n,
      ∃ b : ℕ, 8 ≤ b ∧ Even b ∧ (b : ℝ) ≤ B * rBeta n β ∧
        D.ratio β ((b : ℝ) / 2) b ≤ 1 / 100

/-- Excited states, L7220–L7226 with proof L7228–L7277. Inputs:
`CountInitialWidth.Stmt` and `CountDoubling.Stmt`.
The same bound applies to any legal spectral realization of `RowTrace.Stmt`. -/
def CountTrace.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
   ∀ β p : ℝ, β₀ ≤ β → IsPressure n β p → ∀ D : CountFamily n,
    ∀ (w : ℕ) [NeZero w], 3 ≤ w → C * rBeta n β ≤ w →
      let error := excess n β p w w + D.s β (((w + 1) / 2 : ℕ) : ℝ) w
      0 ≤ error ∧ error ≤ C * Real.exp (-(c * w / rBeta n β))

end SigmaModel
