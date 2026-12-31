module

public import SigmaModel.Defs.Hist.Deletion

/-!
# u.hist.count, u.hist.rates, u.hist.balance (P2:L2022–2059, L2072–2080, L2089–2094).

The envelopes precede the particular strength and period. Separate factorial
balance from counting, so it also applies to arbitrary fixed exclusions.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ComplexConjugate

namespace SigmaModel

/-- P2:L2022–2036. The count includes zero-weight words. -/
def HistoryWordCount.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ (B : ℝ) (Q : ℕ) (b₀ : ℝ), 0 < B ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    let M := logarithmic B Q d.b
    (∀ x k, 1 ≤ k →
      historyReference (rules := d.rules) (budget := d.budget) d.cap
        {g | x ∈ g.sites ∧ g.1.count = k} ≤ ENNReal.ofReal (Real.exp (M * k))) ∧
    ∀ g : d.Word, g.IsHistory d.cap →
      g.sites.Nonempty ∧ (g.sites.card + setDiameter g.sites : ℕ) ≤ M * g.1.count ∧
      SmoothOn (d.localWeight g) Set.univ ∧
      ∀ r m (I : Fin m → X ⊕ Y) v, m ≤ 9 → (∀ i, ‖v i‖ ≤ 1) →
        |jointJet (d.localWeight g) r I v| ≤ Real.exp (M * g.1.count)

/-- P2:L2037–2040. Fix the moment order and reserved drop before increasing
the strength threshold. -/
def HistoryWordSum.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ p c' : ℝ, 0 ≤ p → 0 < c' →
    ∃ B b₀ : ℝ, 0 < B ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ x : Site R R,
      ∫⁻ g in {g : d.Word | x ∈ g.sites},
        ENNReal.ofReal (Real.exp (-c' * d.b * g.1.count +
          p * (g.1.count + setDiameter g.sites)))
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
        ENNReal.ofReal (B * Real.exp (-c' * d.b / 2))

/-- u.hist.rates, P2:L2042–2053. Variation is evaluated on a state admitting
the inserted history, even when that insertion forbids the other addition. -/
def HistoryBirthRates.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
      (∀ γ g, 0 ≤ d.rate E r γ g ∧
        d.rate E r γ g ≤ Real.exp (-2 * c * d.b * g.1.count)) ∧
      Measurable (fun z : d.Collection × d.Word => d.rate E r z.1 z.2) ∧
      ∀ γ g h, d.admits E r γ h → g.IsHistory d.cap →
        |d.rate E r (Collection.insert γ h) g - d.rate E r γ g| ≤
          B * Real.exp (-c * d.b * g.1.count - α * setDistance g.sites h.sites / 2)

/-- u.hist.balance, P2:L2054–2058. Palm balance for all nonnegative
measurable tests on the common marked space. -/
def HistoryInsertionBalance.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ F : d.Collection × d.Word → ℝ≥0∞, Measurable F →
      (∫⁻ γ, ∑ j : J, match γ j with
        | Sum.inl _ => 0
        | Sum.inr g => F (Collection.erase γ j, g) ∂d.π E r) =
      ∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * F (γ, g)
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ∂d.π E r

/-- u.hist.balance, P2:L2089–2094, L2104–2107.
The generator is stationary and its bilinear form is the deletion form. -/
def HistoryGeneratorBalance.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
      (∀ γ g h, d.active E r γ →
        d.rate E r γ g * d.rate E r (Collection.insert γ g) h =
          d.rate E r γ h * d.rate E r (Collection.insert γ h) g) ∧
      ∀ F G : d.Collection → ℂ, Measurable F → Measurable G →
        boundedTest F → boundedTest G →
        Measurable (d.generator E r F) ∧
        Integrable (d.generator E r F) (d.π E r) ∧
        (∫ γ, d.generator E r F γ ∂d.π E r) = 0 ∧
        (∫ γ, conj (G γ) * (-d.generator E r F γ) ∂d.π E r) =
          ∫ γ, ∑ j ∈ members γ,
            conj (G γ - G (Collection.erase γ j)) * (F γ - F (Collection.erase γ j))
          ∂d.π E r

/-- u.hist.diff, P2:L2072–2080. Both row weights used in the weighted
inverse proof, including the unit-weight case. -/
def HistoryRateRows.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ γ g, d.admits E r γ g → ∀ u : ℝ, 0 ≤ u → u ≤ α / 16 →
    ∀ w : d.Word → ℝ,
      (∃ A : Finset (Site R R), A.Nonempty ∧ w = coverWeight d A u) ∨
        (∃ x : Site R R, w = fun h => h.sites.card / spatialWeight d x u h) →
      (∫ h, |d.rate E r (Collection.insert γ g) h - d.rate E r γ h| * w h
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap) ≤ w g / 2

end SigmaModel
