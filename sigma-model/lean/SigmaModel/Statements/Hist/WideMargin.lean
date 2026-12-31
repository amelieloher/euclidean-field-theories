module

public import SigmaModel.Defs.Hist.Match

/-!
# l.hist.local (P2:L2139–2154, L2159–2192)

The spatial rate is fixed from the incoming decay rate alone. Matching
exclusions, common tests at the empty collection, and the smaller history
cap on different grids are explicit.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

/-- l.hist.local/increments, P2:L2148–2154, L2182–2192, with the constants of the logarithmic
margin above any prescribed ones. The premise on the retained match is then supplied by
`HistoryRetainedMatch`, whose own constants are B₁ and Q₁. Between the two margins the short-margin
bound applies, since a logarithmic margin is small compared with the strength. -/
def HistoryWideIncrement.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ (B₁ : ℝ) (Q₁ : ℕ),
    ∃ (B c : ℝ) (Q : ℕ) (b₀ : ℝ), B₁ ≤ B ∧ Q₁ ≤ Q ∧ 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ R' : ℕ, 3 ≤ R' → ∀ [NeZero R'],
    ∀ (X' Y' J' : Type) [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y']
      [Fintype J'] [LinearOrder J'],
    ∀ d' : StepData X' Y' (Site R' R') J' n, d'.b = d.b →
      RuleProperties d' C P c₀ cPath → RuleSmooth d' C P → Incoming d' C P α sStar →
    ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) l, A.Nonempty →
    ∀ m : Compact.Match A A' l, (m.sameGrid = true → d.cap = d'.cap) →
    ∀ p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m,
      MatchedEnergy d d' p C P α sStar →
    ∀ E E', MeasurableSet E → MeasurableSet E' →
      (sStar + logarithmic B Q d.b ≤ l →
        ∃ e : RetainedMatch d d' p (Compact.neighbourhood A (l / 4))
          (Compact.neighbourhood A' (l / 4)), e.exclusions d d' p E E') →
    ∀ r₀ ∈ d.chart, ∀ r₁ ∈ d.chart, ∀ r₀' ∈ d'.chart, ∀ r₁' ∈ d'.chart,
      d.Agree (Finset.univ \ A) r₀ r₁ → d'.Agree (Finset.univ \ A') r₀' r₁' →
      p.agree r₀ r₀' → p.agree r₁ r₁' →
      |(Real.log (d.Z E r₁) - Real.log (d.Z E r₀)) -
        (Real.log (d'.Z E' r₁') - Real.log (d'.Z E' r₀'))| ≤
        B * A.card * Real.exp (-c * d.b - v * l)

end SigmaModel
