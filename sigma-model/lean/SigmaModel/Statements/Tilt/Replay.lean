module

public import SigmaModel.Defs.Tilt.Paths
public import SigmaModel.Defs.Tilt.Reference
public import SigmaModel.Statements.Prob.Sampling
public import SigmaModel.Statements.Geom.ShortRotation

/-!
# u.tilt.marginmoment, u.tilt.component, u.tilt.largecomp (P2:L5668–5704)
The forward coupling is a measurable kernel of the two inputs. Its
marginals retain every failed attempt, so the entropy argument applies.
Margin estimates are conditional on the input pair, before selecting
any future component of failed labels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- Joint forward draw with shared priorities and rejection proposals.
The conditional integrated margin estimate is asserted for every deterministic
connected set. The improved recurrence includes the possibility that the
component choices of the two runs differ after their first different acceptance.
This is the construction at P2:L5668–5693. -/
def TiltReplay.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ (H₀ C : ℝ) (P : ℕ) (Cs : ℝ → ℝ), 1 ≤ H₀ ∧ 1 ≤ C ∧
      (∀ s, 0 < s → s < 1 → 0 < Cs s) ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
      r.ChainInput D →
    ∀ i : Fin s.J, ∃ κ : Kernel (StepInput s hs i) (StepDraw D i),
      IsReplayKernel r D i C P Cs κ

/-- Exceptional child choices from a fixed block, P2:L5695–5704.
The count and radius bound use the actual patch graph, including
connected sets crossing a period cut. -/
def TiltExceptionalCount.Stmt : Prop :=
  ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
  ∃ (C' : ℝ) (P' : ℕ), 1 ≤ C' ∧
  ∀ (g : Grid), g.Legal → ∀ [LinearOrder g.TestLabel],
  ∀ n : ℕ, ∀ d : Hist.StepData g.X g.Y g.Y g.TestLabel n,
    Hist.RuleProperties d C P c₀ cPath → d.block = g.index →
    let M := Nat.ceil (C'*(1+Real.log d.b)^P')
    ∀ y : g.Y, ∀ a : ℕ, 1 ≤ a →
      (∑ A ∈ (connectedTouching d y).filter (fun A => A.card = a),
        (componentChildren d A).card) ≤ (2*M^2)^a ∧
      ∀ A ∈ connectedTouching d y, A.card = a →
        ∀ z ∈ componentChildren d A, siteDist (g.index z) y ≤ M*a

end SigmaModel


