module

public import SigmaModel.Defs.Tilt.Failures
public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Statements.Entropy.Windows
public import SigmaModel.Statements.Prob.Graph

/-!
# l.tilt.fail, u.tilt.onefail, u.tilt.multifail (P2:L5540–5580).
The first assertion concerns a single actual history collection. The counting
assertions take full path laws, with the failed labels read from their records.
No independence between paired runs is required.
-/

@[expose] public section

open MeasureTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- Deletion induction at a fixed endpoint. The birth-rate and summation
bounds have the slack used at P2:L5556–5559. -/
def TiltOneFail.Stmt : Prop :=
  ∀ (X Y J : Type) [Fintype X] [Fintype Y] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [LinearOrder J],
  ∀ (n R : ℕ), 3 ≤ R → ∀ [NeZero R],
  ∀ d : Hist.StepData X Y (Site R R) J n, ∀ r ∈ d.chart,
  ∀ c : ℝ, 0 < c → 0 < d.b →
    IsProbabilityMeasure (d.π ∅ r) →
    (∀ (γ : d.Collection) (g : d.Word), 0 ≤ d.rate ∅ r γ g ∧
      d.rate ∅ r γ g ≤ Real.exp (-2*c*d.b*g.1.count)) →
    (∀ j : J, ∫⁻ g in {g : d.Word | j ∈ g.1.failures},
      ENNReal.ofReal (Real.exp (-c*d.b*g.1.count))
        ∂Hist.historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ 1) →
    (∀ F : d.Collection × d.Word → ℝ≥0∞, Measurable F →
      (∫⁻ γ : d.Collection, ∑ j : J, match γ j with
        | Sum.inl _ => 0
        | Sum.inr g => F (Hist.Collection.erase γ j, g) ∂d.π ∅ r) =
      ∫⁻ γ : d.Collection, ∫⁻ g : d.Word, ENNReal.ofReal (d.rate ∅ r γ g) * F (γ,g)
        ∂Hist.historyReference (rules := d.rules) (budget := d.budget) d.cap ∂d.π ∅ r) →
    ∀ T : Finset J, MeasurableSet {γ : d.Collection | T ⊆ failedLabels d γ} ∧
      (d.π ∅ r) {γ | T ⊆ failedLabels d γ} ≤
        ENNReal.ofReal (Real.exp (-c*d.b*T.card))

/-- Iterated conditional probability for all prescribed levels. The tests
may also retain a fixed measurable event in the coarser history.
This is the reverse iteration in P2:L5560–5563. -/
def TiltMultiFail.Stmt : Prop :=
  ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    (J : I → Type) [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ∀ l, Ω → Finset (J l)) (b : I → ℝ) (c : ℝ),
    0 < c → (∀ l, 0 < b l) →
    (∀ l (A : Finset (J l)), MeasurableSet {z | A ⊆ F l z}) →
    (∀ (T : ∀ l, Finset (J l)) l,
      P {z | ∀ k, l ≤ k → T k ⊆ F k z} ≤
        ENNReal.ofReal (Real.exp (-c*b l*(T l).card)) *
          P {z | ∀ k, l < k → T k ⊆ F k z}) →
    ∀ T : ∀ l, Finset (J l),
      P {z | ∀ l, T l ⊆ F l z} ≤
        ENNReal.ofReal (Real.exp (-c * ∑ l, b l*(T l).card))

/-- Counting prescribed translates, P2:L5565–5573. A degree bound on the
collision graph suffices. The counts are cardinalities of distinct labels,
so this also handles wrapped prescriptions. -/
def TiltFailureCount.Stmt : Prop :=
  ∀ (Ω I A : Type) [MeasurableSpace Ω] [Fintype I] [Fintype A] [DecidableEq A]
    (J : I → Type) [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)]
    (P T : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure T]
    (F : ∀ l, Ω → Finset (J l)) (b : I → ℝ) (c : ℝ),
    0 < c → (∀ l, 0 < b l) → 0 < Fintype.card A → klDiv T P ≠ ∞ →
    (∀ l (S : Finset (J l)), MeasurableSet {z | S ⊆ F l z}) →
    (∀ S : ∀ l, Finset (J l),
      P {z | ∀ l, S l ⊆ F l z} ≤
        ENNReal.ofReal (Real.exp (-c * ∑ l, b l*(S l).card))) →
    ∀ (prescr : A → ∀ l, Finset (J l)) (N : I → ℕ) (d : ℕ),
      (∀ x l, (prescr x l).card = N l) →
      (∀ x, (Finset.univ.filter fun y : A =>
        x ≠ y ∧ ∃ l, (prescr x l ∩ prescr y l).Nonempty).card ≤ d) →
      (∑ x, T.real {z | ∀ l, prescr x l ⊆ F l z}) / Fintype.card A ≤
        (Real.exp 1 - 1)*Real.exp (-c * ∑ l, b l * N l) +
          (1+(d : ℝ))*(klDiv T P).toReal / Fintype.card A

/-- Paired prescribed failures. Explicit entropy error in P2:L5575–5579,
uniform over all couplings of the full augmented laws at each anchor.
The geometry supplies d ≤ ∑ N_l² for fixed translated label patterns.
Empty prescriptions have probability one. -/
def TiltFail.Stmt : Prop :=
  ∀ c : ℝ, 0 < c → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
  ∀ (Ω I A : Type) [MeasurableSpace Ω] [Fintype I] [Fintype A] [DecidableEq A]
    (J : I → Type) [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)]
    (P T : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure T]
    (F : ∀ l, Ω → Finset (J l)) (b : I → ℝ),
    (∀ l, H₀ ≤ b l) → 0 < Fintype.card A → klDiv T P ≠ ∞ →
    (∀ l (S : Finset (J l)), MeasurableSet {z | S ⊆ F l z}) →
    (∀ S : ∀ l, Finset (J l),
      P {z | ∀ l, S l ⊆ F l z} ≤
        ENNReal.ofReal (Real.exp (-c * ∑ l, b l*(S l).card))) →
    ∀ (prescr : A → ∀ l, Finset (J l)) (N : I → ℕ) (d : ℕ),
      (∀ x l, (prescr x l).card = N l) →
      (∀ x, (Finset.univ.filter fun y : A =>
        x ≠ y ∧ ∃ l, (prescr x l ∩ prescr y l).Nonempty).card ≤ d) →
      ∀ π : A → Measure (Ω × Ω),
        (∀ x, Bg.IsCoupling T P (π x)) →
        (∑ x, (π x).real {z | ∀ l, prescr x l ⊆ F l z.1 ∪ F l z.2}) /
          Fintype.card A ≤
          Real.exp (-(c/4) * ∑ l, b l*N l) +
            2^(∑ l, N l)*Real.sqrt ((1+(d : ℝ))*(klDiv T P).toReal / Fintype.card A)

end SigmaModel

