module

public import SigmaModel.Defs.Scales
public import SigmaModel.Statements.Excess.Spectral
public import SigmaModel.Statements.Excess.Limits

/-! l.count.slope for the model (L7150–L7211). -/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- l.count.slope, L7150–L7155, for the model, with the limits of L7125–L7148 it speaks of.
The constants stand before the spectra, the pressure, the ultrafilter and the limit.
Here s₀ = 1; the paper takes 2 + 64 r₀/h, and `CountBoundedWindow.Stmt` bounds the excess of
the square of side h. Inputs: `CountRealTime.Stmt`, `LocRectanglePressure.Stmt`,
`CountBoundedWindow.Stmt`, `CountExcessBound.Stmt`, `CountCompactness.Stmt`, `CountShape.Stmt`,
`CountNormLimit.Stmt`, `CountShiftedPower.Stmt`, `CountRotation.Stmt`, `CountContinuation.Stmt`,
`CountSlopeDecay.Stmt`. -/
def CountSlope.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
  ∀ H ≥ H₀, ∃ C C' δ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (D : CountFamily n) (p : ℝ → ℝ), (∀ β, 0 < β → IsPressure n β (p β)) →
    let h : ℝ → ℕ := fun β => L ^ gridTop n L H β
    ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop →
      (∃ G : ℝ → ℝ → ℝ, CountLimit U h (D.g p) 1 C G) ∧
      ∀ G : ℝ → ℝ → ℝ, CountLimit U h (D.g p) 1 C G →
        CountLimitShape 1 C G ∧ CountNormLimits U h 1 G (D.a p) D.s ∧
        ∀ X : ℝ, 2 ≤ X → countSlope 1 G X ≤ C' * X ^ (-δ)

end SigmaModel
