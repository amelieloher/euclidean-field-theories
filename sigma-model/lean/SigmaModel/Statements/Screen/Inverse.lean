module

public import SigmaModel.Defs.Screen.Profiles

/-! x.s1415.norms, exterior inverse norms (L5895–L5901, L5928–L5933, L6034–L6068). -/

@[expose] public section

namespace SigmaModel

open FormCalc

/-- Measurability in the exterior of the conditional inverse norm for the joint graph.
Use Bg.FormCore.Stmt and FormCalc.HodgeNormDual.Stmt. Each smooth dual test gives a continuous
function of the exterior, using the explicit conditional density and the smooth codifferential.
Their supremum is lower semicontinuous. The graph projection is a contraction. The finitely many
components on X are bounded on the compact product of spheres, so the inverse is integrable for
every finite exterior measure. -/
def ScreenInverseMeasurable.Stmt : Prop :=
  ∀ (n t w p : ℕ), 2 ≤ n → ∀ (β h : ℝ), 0 < β → 0 < h → ∀ (X : Finset (Site t w))
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ),
    (∀ I, Continuous fun q => V q I) →
    Measurable (screenBoxInverse β h X V) ∧
    (∃ C, ∀ η, screenBoxInverse β h X V η ≤ C) ∧
    ∀ η η' : Config (Site t w) n, (∀ x ∉ X, η x = η' x) →
      screenBoxInverse β h X V η = screenBoxInverse β h X V η'

end SigmaModel
