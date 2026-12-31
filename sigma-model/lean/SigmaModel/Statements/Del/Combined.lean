module

public import SigmaModel.Statements.Del.Reverse
public import SigmaModel.Statements.Grad.Projection

/-!
# x.del.combined, P2:L3731–3739, L4528–4533
Sum over centres after the supremum over omissions. The bound is uniform
in the number and positions of omitted factors. As in the paper (P2:L984–997, L3525) the
tests are fixed before the constants, and their reserved penalties are positive from ε on:
the input marginal of p.cpt.omit, used at P2:L3735, needs both.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Grad Stiff Del MeasureTheory
open scoped ContDiff

/-- The sum over the centres of the largest reverse costs over the omissions. -/
def DelCombinedCost.Stmt : Prop :=
  ∀ (L : ℕ) (C α c₀ cPath u c Kvel B : ℝ), 10 ≤ L → 1 ≤ C →
    0 < α → 0 < c₀ → 0 < cPath → 0 < u → u ≤ α/16 →
    0 < c → 1 ≤ Kvel → 0 < B →
    ∀ t : Tests, (∀ s ≥ t.ε, 0 < t.B t.δ s) →
    ∀ P sStar : ℕ, ∃ C' b₀ : ℝ, 0 < C' ∧ 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel]
      (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
      (θ : ℝ) (alloc : Allocation g), g.L = L → b₀ ≤ D.b → D.tests = t →
      GradObservationInput D p θ alloc C α c₀ cPath P sStar →
    ∀ W, (∀ q : Config g.X 3, q ∈ chart D.tests.τ →
      ∀ v, Tangent q v → countSq v/2 ≤ metric Kvel W q v ∧
        metric Kvel W q v ≤ B*countSq v) →
    ∀ f : Config g.X 3 → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      costIntegrable D.tests D.b Kvel D.incoming.U W f →
      let U' := D.output θ
      let μ := omittedLaw D.tests (D.b*θ) U'
      let R := removalCost D.tests (D.b*θ) U' (fun o => residualRemoval D p u o f)
      (∀ o E, Integrable (DelReverseCost D p u c f o) (μ E)) ∧
      ∑ o, sSup (Set.range fun E : Finset g.Y =>
        ∫ V, DelReverseCost D p u c f o V ∂μ E) ≤
          C'*(gradientCost D.tests D.b Kvel D.incoming.U W f + Real.exp (-c*D.b)*R)

end SigmaModel
