module

public import SigmaModel.Defs.Hist.Deletion

/-!
# l.hist.inverse (P2:L1997–2016, L2059–2134).

Use an all-point bounded measurable inverse on active states, extended
by zero elsewhere. Existence, oscillation, energy and the score bound are
separate obligations. No inverse is chosen before existence.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ComplexConjugate ContDiff

namespace SigmaModel

/-- l.hist.inverse/moments, P2:L2011–2016, L2059.
The moment order is fixed before the constants and the strength threshold. -/
def HistoryMoments.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ p : ℝ, 1 ≤ p → ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart, ∀ x : Site R R,
      d.moment E r x p ≤ B * Real.exp (-c * d.b)

/-- u.hist.inverseexists, P2:L2082–2087.
At a fixed strength and volume use an explicit uniformized holding kernel.
The common inverse of measurable endpoint-dependent tests is jointly measurable. -/
def HistoryInverseExists.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E →
      (∀ r ∈ d.chart, ∀ F : d.Collection → ℂ, Measurable F → boundedTest F →
        ∃! G, d.inverseEquation E r F G) ∧
      ∀ F : State X Y n × d.Collection → ℂ, Measurable F → boundedTest F →
      ∃ G : State X Y n × d.Collection → ℂ, Measurable G ∧
        ∀ r ∈ d.chart, d.inverseEquation E r (fun γ => F (r, γ)) (fun γ => G (r, γ))

/-- u.hist.inverseexists/oscillation, P2:L2083–2087, L2163.
The integrated oscillation estimate is used also for arbitrary bounded tests
whose insertion differences are dominated by a spatial weight. -/
def HistoryInverseOscillation.Stmt : Prop :=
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
    ∀ F G : d.Collection → ℂ, Measurable F → boundedTest F →
      d.inverseEquation E r F G →
    ∀ (u K : ℝ) (A : Finset (Site R R)), 0 ≤ u → u ≤ α / 16 → 0 ≤ K →
      A.Nonempty →
      (∀ γ g, d.admits E r γ g →
        ‖d.delta E r F γ g‖ ≤ K * coverWeight d A u g) →
      ∀ γ g, d.admits E r γ g →
        ‖d.delta E r G γ g‖ ≤ 2 * K * coverWeight d A u g

/-- l.hist.inverse/energy, P2:L2005–2008, L2089–2108.
The unit-weight variance inequality also covers complex tests. -/
def HistoryInverseEnergy.Stmt : Prop :=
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
    ∀ F G : d.Collection → ℂ, Measurable F → boundedTest F →
      d.inverseEquation E r F G →
      (∀ x u, 0 ≤ u → u ≤ α / 16 →
        d.form E r (spatialWeight d x u) G ≤ 4 * d.form E r (spatialWeight d x u) F) ∧
      (∫ γ, ‖F γ - ∫ η, F η ∂d.π E r‖ ^ 2 ∂d.π E r) ≤
        2 * d.form E r (fun _ => 1) F

/-- u.hist.fisher, P2:L2110–2128.
The birth score uses a reciprocal weight. No division by zero factors occurs. -/
def HistoryBirthScore.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart, ∀ z : X ⊕ Y,
    ∀ v : Amb n, ‖v‖ ≤ 1 → ∀ u : ℝ, 0 ≤ u → u ≤ α / 16 →
      Measurable (d.score E r z v) ∧
      Integrable (fun γ => (d.score E r z v γ) ^ 2) (d.π E r) ∧
      (∀ γ g, d.admits E r γ g →
        d.score E r z v (Collection.insert γ g) - d.score E r z v γ =
          d.birthScore E r z v γ g) ∧
      (∫⁻ γ, ∫⁻ g, ENNReal.ofReal
        (d.rate E r γ g * (d.birthScore E r z v γ g) ^ 2 /
          spatialWeight d (d.blockOf z) u g)
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ∂d.π E r) ≤
        ENNReal.ofReal (B * Real.exp (-c * d.b))

/-- l.hist.inverse/score, P2:L2009, L2129–2134. The real score is in the
antilinear first argument of covariance. -/
def HistoryScoreCovariance.Stmt : Prop :=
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
    ∀ z : X ⊕ Y, ∀ v : Amb n, ‖v‖ ≤ 1 → ∀ u : ℝ, 0 ≤ u → u ≤ α / 16 →
    ∀ F : d.Collection → ℂ, Measurable F → boundedTest F →
      ‖histCov (d.π E r) (fun γ => (d.score E r z v γ : ℂ)) F‖ ^ 2 ≤
        B * Real.exp (-c * d.b) * d.form E r (spatialWeight d (d.blockOf z) u) F

/-- u.hist.score, P2:L1997–2001. The hypotheses on tests permit local smooth
extensions from the input support and dominated differentiation at fixed volume. -/
def HistoryScoreIdentity.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ E : Set d.Word, MeasurableSet E →
    ∀ F : State X Y n × d.Collection → ℂ, Measurable F →
      (∀ γ, ContDiffOn ℝ 1 (normalizedExtension (fun r => F (splitState r, γ)))
        (ambientChart (splitState ⁻¹' d.chart))) →
      (∀ K : Set (State X Y n), IsCompact K → K ⊆ d.chart →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ K, ∀ γ z v, ‖v‖ ≤ 1 →
          ‖F (r, γ)‖ + ‖complexJet (fun r' => F (r', γ)) r ![z] ![v]‖ ≤ M) →
    ∀ r ∈ d.chart, ∀ z v, ‖v‖ ≤ 1 →
      complexJet (fun r' => ∫ γ, F (r', γ) ∂d.π E r') r ![z] ![v] =
        (∫ γ, complexJet (fun r' => F (r', γ)) r ![z] ![v] ∂d.π E r) +
        histCov (d.π E r) (fun γ => (d.score E r z v γ : ℂ)) (fun γ => F (r, γ))


/-- l.hist.inverse/energy and score, P2:L2005–2010, with the inverse existence
included. The moment-order threshold is given separately in HistoryMoments. -/
def HistoryInverseResult.Stmt : Prop :=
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
    ∀ F : d.Collection → ℂ, Measurable F → boundedTest F →
      (∃! G, d.inverseEquation E r F G) ∧
      (∀ G, d.inverseEquation E r F G →
        (∀ x u, 0 ≤ u → u ≤ α / 16 →
          d.form E r (spatialWeight d x u) G ≤ 4 * d.form E r (spatialWeight d x u) F) ∧
        (∫ γ, ‖F γ - ∫ η, F η ∂d.π E r‖ ^ 2 ∂d.π E r) ≤
          2 * d.form E r (fun _ => 1) F) ∧
      ∀ z v, ‖v‖ ≤ 1 → ∀ u : ℝ, 0 ≤ u → u ≤ α / 16 →
        ‖histCov (d.π E r) (fun γ => (d.score E r z v γ : ℂ)) F‖ ^ 2 ≤
          B * Real.exp (-c * d.b) * d.form E r (spatialWeight d (d.blockOf z) u) F

end SigmaModel


