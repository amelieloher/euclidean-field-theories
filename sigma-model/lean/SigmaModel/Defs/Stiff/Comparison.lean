module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Defs.Moves.Match

/-!
# x.clk.grid-comparison, P2:L2741–2756,L2762–2885,L2912–2933
The aligned equal partition uses the lifted lower-left corner, not a fixed
unshifted reference column. The empty strip of long intervals is allowed.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred

namespace SigmaModel.Stiff

noncomputable section

def blockStart (g : Grid) (Y : Lattice) : Lattice :=
  fun i => (Y i / (g.coarse : ℤ)) * g.fine +
    axisStart g.L g.remainder (Y i % (g.coarse : ℤ)).toNat

def alignedPrediction (g gbar : Grid) (φ : ℝ → ℝ) (Cbar : Lattice → Lattice → ℝ)
    (x Y : Lattice) : ℝ :=
  gbar.liftP φ Cbar (x - blockStart g Y + g.L • Y) Y

def PredictionComparison (g gbar : Grid) (φ : ℝ → ℝ)
    (C Cbar : Lattice → Lattice → ℝ) (α a B : ℝ) : Prop :=
  ∀ x Y, let Y₀ := (Periods.square g.coarse g.coarse).proj Y
    |g.liftP φ C x Y - alignedPrediction g gbar φ Cbar x Y| ≤
      B / g.L * Real.exp (-α * cutDistance Y₀ / g.L -
        a * stepNorm (g.liftIndex x - Y))

/-- All margins after absorbing the logarithmic history-support threshold
into the exponential strength factor (P2:L2800–2817). -/
def HistoryIncrement {g g' : Grid} {d : ℕ} (D : ConditionalData g d)
    (D' : ConditionalData g' d) (same : Bool) (C c rate : ℝ) : Prop :=
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ), ∀ m : Match A A' s,
    m.sameGrid = same →
    ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
    ∀ r₀ ∈ D.HistoryDomain, ∀ r₁ ∈ D.HistoryDomain,
    ∀ r₀' ∈ D'.HistoryDomain, ∀ r₁' ∈ D'.HistoryDomain,
      (∀ x, g.index x ∉ A → r₀.1 x = r₁.1 x) →
      (∀ Y ∉ A, r₀.2 Y = r₁.2 Y) →
      (∀ x, g'.index x ∉ A' → r₀'.1 x = r₁'.1 x) →
      (∀ Y ∉ A', r₀'.2 Y = r₁'.2 Y) →
      P.agree r₀ r₀' → P.agree r₁ r₁' →
      |(Real.log (D.Z r₁) - Real.log (D.Z r₀)) -
        (Real.log (D'.Z r₁') - Real.log (D'.Z r₀'))| ≤
          C * A.card * Real.exp (-c * D.b - rate * s)

def CentreAgreement {g g' : Grid} {d : ℕ} (D : ConditionalData g d)
    (D' : ConditionalData g' d) (same : Bool) (smin : ℕ) : Prop :=
  ∀ V ∈ chart (4*D.tests.τ), ∀ V' ∈ chart (4*D'.tests.τ),
  ∀ x x' s, smin ≤ s →
    ∀ m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s,
      m.sameGrid = same → g.MatchedSites g' x x' s m → m.agree V V' →
      D.centres V x = D'.centres V' x'

end
end SigmaModel.Stiff
