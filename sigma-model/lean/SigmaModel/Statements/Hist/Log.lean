module

public import SigmaModel.Defs.Hist.Jets

/-!
# p.hist.log (P2:L2200–2300)

The inserted-factor formula includes second and higher derivatives of
factors that vanish. The factorization is of normalized derivatives,
and the final cancellation uses the finite partition polynomial.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ContDiff

namespace SigmaModel

/-- u.hist.insertjets, P2:L2213–2241. The integral identity holds with marked
insertions on closed supports, and all fixed exclusions. -/
def HistoryJetInsertion.Stmt : Prop :=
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
    ∀ m (I : Fin m → X ⊕ Y) v, admissibleJet I → (∀ i, ‖v i‖ ≤ 1) →
      Measurable (insertionTest d E Set.univ r I v) ∧
      MemLp (insertionTest d E Set.univ r I v) 2 (d.π E r) ∧
      d.normalizedJet E r I v Finset.univ =
        ∫ γ, insertionTest d E Set.univ r I v γ ∂d.π E r

/-- u.hist.localjets and u.hist.jetfactor/short, P2:L2243–2287. One size `M` of short
histories serves the localisation and the factorisation, and it tends to infinity with
the strength (`1 ≤ Q`). The short test depends only on the retained histories meeting the
indicated neighbourhood, and it separates across two distant label groups. The comparisons
of two short tests are for collections of histories: a word which is no history may have
distant patches and no failure. -/
def HistoryJetLocalisation.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ (B : ℝ) (Q : ℕ) (b₀ : ℝ), 0 < B ∧ 1 ≤ Q ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ m (I : Fin m → X ⊕ Y) w, admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
    ∀ s : ℕ, 1 ≤ s →
      let M := logarithmic B Q d.b
      let F := insertionTest d E Set.univ r I w
      let F' := shortInsertionTest d E r M s I w
      Measurable F' ∧
      (∀ γ, F' γ = F' (localRestriction d (Compact.neighbourhood
        (jetSites d I Finset.univ) s) γ)) ∧
      (∀ γ, |F' γ| ≤ B * d.b ^ Q * Real.exp (B * s / M)) ∧
      (∫ γ, |F γ - F' γ| ^ 2 ∂d.π E r) ≤
        (B * d.b ^ Q * Real.exp (-v * s)) ^ 2 ∧
      (∀ r' ∈ d.chart,
        d.Agree (Compact.neighbourhood (jetSites d I Finset.univ) (4 * s)) r r' →
        ∀ γ : d.Collection, Collection.Valid d.cap γ →
        |F' γ - shortInsertionTest d E r' M s I w γ| ≤
          B * d.b ^ Q * Real.exp (-v * s)) ∧
      ∀ A D : Finset (Fin m), A.Nonempty → D.Nonempty → Disjoint A D →
        A ∪ D = Finset.univ →
        10 * s ≤ setDistance (jetSites d I A) (jetSites d I D) →
        ∀ γ : d.Collection, Collection.Valid d.cap γ →
        |F' γ -
          shortInsertionTest d E r M s (I ∘ A.orderEmbOfFin rfl)
            (w ∘ A.orderEmbOfFin rfl) γ *
          shortInsertionTest d E r M s (I ∘ D.orderEmbOfFin rfl)
            (w ∘ D.orderEmbOfFin rfl) γ| ≤ B * d.b ^ Q * Real.exp (-v * s)

/-- u.hist.jetfactor, P2:L2278–2287. Empty derivative list has normalized
derivative one, so only two nonempty groups need the estimate. -/
def HistoryJetFactorization.Stmt : Prop :=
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
    ∀ m (I : Fin m → X ⊕ Y) w, admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
      (d.normalizedJet E r I w ∅ = 1) ∧
      (∀ A : Finset (Fin m), A.Nonempty →
        |d.normalizedJet E r I w A| ≤ B * Real.exp (-c * d.b)) ∧
      ∀ A D : Finset (Fin m), A.Nonempty → D.Nonempty → Disjoint A D →
        ∀ s : ℕ, 1 ≤ s → 10 * s ≤ setDistance (jetSites d I A) (jetSites d I D) →
        |d.normalizedJet E r I w (A ∪ D) -
          d.normalizedJet E r I w A * d.normalizedJet E r I w D| ≤
          B * Real.exp (-c * d.b - v * s)

/-- u.hist.jetfactor/agreement, P2:L2288–2291. -/
def HistoryJetAgreement.Stmt : Prop :=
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
    ∀ m (I : Fin m → X ⊕ Y) w, admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
    ∀ A : Finset (Fin m), A.Nonempty → ∀ s : ℕ, 1 ≤ s →
      d.Agree (Compact.neighbourhood (jetSites d I A) (4 * s)) r r' →
      |d.normalizedJet E r I w A - d.normalizedJet E r' I w A| ≤
        B * Real.exp (-c * d.b - v * s)

/-- b.hist.mixed-product, P2:L2293–2296. The finite logarithm coefficient
uses exactly the partition coefficients of the cumulant formula. -/
def HistoryLogPolynomial.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ m (I : Fin m → X ⊕ Y) v, admissibleJet I →
      d.logJet E r I v = probLogJet Finset.univ (d.normalizedJet E r I v)

/-- p.hist.log/decay, P2:L2200–2203, L2293–2298. -/
def HistoryLogDecay.Stmt : Prop :=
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
    ∀ m (I : Fin m → X ⊕ Y) w, admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
      |d.logJet E r I w| ≤ B * Real.exp (-c * d.b - v * diameter (d.blockOf ∘ I))

/-- p.hist.log/agree, P2:L2204–2208, L2299.
For large diameter use decay at both endpoints. For small diameter all
labelled sites lie inside the matching ball. -/
def HistoryLogAgreement.Stmt : Prop :=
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
    ∀ m (I : Fin m → X ⊕ Y) w, admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
    ∀ i l, d.Agree (ball (d.blockOf (I i)) l) r r' →
      |d.logJet E r I w - d.logJet E r' I w| ≤ B * Real.exp (-c * d.b - v * l)

/-- u.hist.insertjets/moment, P2:L2228–2241. Uses the differentiated-factor
drop before taking a moment; deleted or excluded histories remain admissible. -/
def HistoryInsertionSmallness.Stmt : Prop :=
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
    ∀ m (I : Fin m → X ⊕ Y) v, admissibleJet I → (∀ i, ‖v i‖ ≤ 1) →
      (∫ γ, |insertionTest d E Set.univ r I v γ| ^ 2 ∂d.π E r) ≤
        (B * Real.exp (-c * d.b)) ^ 2

end SigmaModel




