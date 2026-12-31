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

/-- u.hist.restrict, P2:L2159–2169.
Suppress histories leaving a neighbourhood or with a large failure count. -/
def HistoryRestriction.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ cStar : ℝ, 0 < cStar →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E Bex : Set d.Word, MeasurableSet E → MeasurableSet Bex →
    ∀ r ∈ d.chart, ∀ (A : Finset (Site R R)) (l : ℕ), A.Nonempty →
    (∀ g ∈ Bex, ¬ g.sites ⊆ Compact.neighbourhood A l ∨ cStar * l ≤ g.1.count) →
    ∀ F : d.Collection → ℂ, localTest d A F → (∀ γ, ‖F γ‖ ≤ 1) →
      ‖(∫ γ, F γ ∂d.π E r) - ∫ γ, F γ ∂d.π (E ∪ Bex) r‖ ≤
        B * A.card * Real.exp (-c * d.b - v * l)

/-- l.hist.local/cov, P2:L2143–2145, L2170–2174. -/
def HistoryLocalCovariance.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ A D : Finset (Site R R), A.Nonempty → D.Nonempty →
    ∀ F G : d.Collection → ℂ, localTest d A F → localTest d D G →
      (∀ γ, ‖F γ‖ ≤ 1) → (∀ γ, ‖G γ‖ ≤ 1) →
      ‖histCov (d.π E r) F G‖ ≤
        B * A.card * Real.exp (-c * d.b - v * setDistance A D)

/-- l.hist.local/agree, P2:L2146–2147, L2176–2180.
The identity match permits wrapped neighbourhoods of the whole grid. -/
def HistoryLocalAgreement.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E E' : Set d.Word, MeasurableSet E → MeasurableSet E' →
    ∀ r ∈ d.chart, ∀ r' ∈ d.chart, ∀ (A : Finset (Site R R)) (l : ℕ), A.Nonempty →
      d.Agree (Compact.neighbourhood A l) r r' →
      (∀ g : d.Word, g.sites ⊆ Compact.neighbourhood A l → (g ∈ E ↔ g ∈ E')) →
    ∀ F : d.Collection → ℂ, localTest d A F → (∀ γ, ‖F γ‖ ≤ 1) →
      ‖(∫ γ, F γ ∂d.π E r) - ∫ γ, F γ ∂d.π E' r'‖ ≤
        B * A.card * Real.exp (-c * d.b - v * l)

/-- P2:L2182–2187, L2808–2817. Summing logarithms of singleton absence
probabilities controls one increment even at a short matching margin. -/
def HistoryLogIncrement.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart, ∀ r' ∈ d.chart,
    ∀ A : Finset (Site R R), d.Agree (Finset.univ \ A) r r' →
      |Real.log (d.Z E r') - Real.log (d.Z E r)| ≤ B * A.card * Real.exp (-c * d.b)

/-- u.hist.restrict/match, P2:L2176. Local labels and marks induce the
measurable correspondence of the canonical, retained collections. -/
def HistoryRetainedMatch.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ (B : ℝ) (Q : ℕ) (b₀ : ℝ), 0 < B ∧ 1 ≤ b₀ ∧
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
    ∀ m : Compact.Match A A' l,
    ∀ p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m,
      sStar + logarithmic B Q d.b ≤ l → Nonempty (MatchedRules d d' p) →
    ∀ U U', U ⊆ Compact.neighbourhood A (l / 4) →
      U' ⊆ Compact.neighbourhood A' (l / 4) →
      (∀ x : Compact.neighbourhood A l, x.val ∈ U ↔ (m.equiv x).val ∈ U') →
      Nonempty (RetainedMatch d d' p U U')

/-- l.hist.local/agree across grids, P2:L2176–2180.
At short margins the rare-coverage estimate needs agreement at the empty
collection. At long margins the retained test and exclusions must coincide. -/
def HistoryMatchedAgreement.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ (B c : ℝ) (Q : ℕ) (b₀ : ℝ), 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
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
    ∀ r ∈ d.chart, ∀ r' ∈ d'.chart, p.agree r r' →
    ∀ F : d.Collection → ℂ, ∀ F' : d'.Collection → ℂ,
      localTest d A F → localTest d' A' F' → (∀ γ, ‖F γ‖ ≤ 1) →
      (∀ γ, ‖F' γ‖ ≤ 1) → F empty = F' empty →
      (sStar + logarithmic B Q d.b ≤ l →
        ∃ e : RetainedMatch d d' p (Compact.neighbourhood A (l / 4))
          (Compact.neighbourhood A' (l / 4)),
          e.exclusions d d' p E E' ∧ ∀ γ, F γ.val = F' (e.collections γ).val) →
      ‖(∫ γ, F γ ∂d.π E r) - ∫ γ, F' γ ∂d'.π E' r'‖ ≤
        B * A.card * Real.exp (-c * d.b - v * l)

/-- l.hist.local/increments, P2:L2148–2154, L2182–2192.
The same retained correspondence serves at both endpoints of the change. -/
def HistoryMatchedIncrement.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ (B c : ℝ) (Q : ℕ) (b₀ : ℝ), 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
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
