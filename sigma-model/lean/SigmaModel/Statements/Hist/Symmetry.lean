module

public import SigmaModel.Defs.Hist.Symmetry

/-!
# p.cpt.history symmetry (P2:L1864, L2993)
Uniform priorities leave the full reference symmetries intact.
The same holds for orthogonal rotations of all spins (P2:L1769).
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

def HistorySymmetry.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ s : StepSymmetry d, s.Valid d →
      (d.jointLaw.map Prod.fst).map (s.act d) = d.jointLaw.map Prod.fst ∧
      ∀ r ∈ d.chart, d.Z ∅ (s.act d r) = d.Z ∅ r ∧
        ((d.weights ∅).reverse r).map (fun q => q ∘ s.fine.symm) =
          (d.weights ∅).reverse (s.act d r)

/-- p.cpt.history, invariance under `O(n)`, P2:L1769, L1864, L2993: the marginal of the
output, the partition function on the chart and the reverse kernel. The cutoffs are read on the
chart only, since a history of positive weight stays there; `ObservationStep` and `TerminalStep`
prescribe them only there. -/
def HistoryRotation.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ),
    1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, RuleProperties d C P c₀ cPath → RuleSmooth d C P →
      (∀ j, (d.rules j).RotationEquivariant) →
    ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
      let rot : State X Y n → State X Y n := fun r => (rotConfig a r.1, rotConfig a r.2)
      (∀ r, r ∈ d.chart ↔ rot r ∈ d.chart) → (∀ r, r ∈ d.output ↔ rot r ∈ d.output) →
      (∀ r ∈ d.chart, d.energy (rot r) = d.energy r) →
      (∀ z, ∀ r ∈ d.chart, d.cutoff z (rot r) = d.cutoff z r) →
      (d.jointLaw.map Prod.fst).map rot = d.jointLaw.map Prod.fst ∧
      ∀ r ∈ d.chart, d.Z ∅ (rot r) = d.Z ∅ r ∧
        ((d.weights ∅).reverse r).map (rotConfig a) = (d.weights ∅).reverse (rot r)

end SigmaModel
