module

public import SigmaModel.Defs.Hist.Hypotheses

/-!
# u.clk.history-input, one pair of constants, P2:L1508–1520

The data statements of the histories give the rule properties at one pair (C,P). The chain
needs them at a larger pair, which also covers the incoming bounds. All bounds are monotone
except those on the budget and the cap, so only these two numbers of the step data change.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

/-- Rule properties at any larger constants and smaller drops, for the same step data up to
the budget and the cap. The two numbers depend only on the number of rules, the volume and the
new constant, so one choice serves a whole family of trial ratios. -/
def RuleRaise.Stmt : Prop :=
  ∀ (J : Type) [Fintype J] [LinearOrder J] (R : ℕ) [NeZero R] (C' : ℝ), 1 ≤ C' →
  ∃ budget cap : ℕ,
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (n : ℕ),
  ∀ (d : StepData X Y (Site R R) J n) (C c₀ cpath : ℝ) (P : ℕ),
    RuleProperties d C P c₀ cpath → RuleSmooth d C P →
  ∀ (c₀' cpath' : ℝ) (P' : ℕ), C ≤ C' → P ≤ P' →
    0 < c₀' → c₀' ≤ c₀ → 0 < cpath' → cpath' ≤ cpath →
    RuleProperties { d with budget := budget, cap := cap } C' P' c₀' cpath' ∧
    RuleSmooth { d with budget := budget, cap := cap } C' P'

end SigmaModel
