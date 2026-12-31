module

public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Defs.Hist.Prefix

/-!
# p.del.removal (P2:L3708–3724)
The prefix orders of l.hist.prefix and the increments of a test along the prefixes of
one label.
-/

@[expose] public section

namespace SigmaModel.Del

open MeasureTheory Compact Hist
open scoped ENNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] (p : StepData X Y (Site R R) J n)

/-- A good prefix order with the measurability of its events, pairs and paths. -/
def IsPrefixOrder (o : PrefixOrder p) : Prop :=
  PrefixOrder.Good p o ∧
  (∀ t j, MeasurableSet {z : State X Y n × p.Word | o.occurs p t j z.2}) ∧
  (∀ t j, Measurable (o.pair p t j)) ∧
  ∀ t j, Measurable (fun z : ℝ × (State X Y n × p.Word) => o.path p t j z.1 z.2)

/-- Under any imposed successes the squared increment of f at the t-th failure of the
history of label j is at most `exp (-c b (t-1))` times `M j`. -/
def IncrementBound (o : PrefixOrder p) (f : Config X n → ℂ) (c b : ℝ)
    (M : J → ℝ≥0∞) : Prop :=
  ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j,
    (∫⁻ z, ENNReal.ofReal (‖f z.1 - f z.2‖^2) ∂o.pairLaw p F t j) ≤
      ENNReal.ofReal (Real.exp (-c*b*((t-1 : ℕ) : ℝ))) * M j

end SigmaModel.Del
