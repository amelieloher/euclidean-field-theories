module

public import SigmaModel.Defs.Hist.Hypotheses

/-!
# p.cpt.history (P2:L1864), reference symmetry (P2:L2993)
A permutation of the entire torus, including wrapped translations.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Hist

open Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

structure StepSymmetry where
  block : Site R R ≃ Site R R
  fine : X ≃ X
  observation : Y ≃ Y
  label : J ≃ J
  mark : (j : J) → (d.rules j).Mark ≃ᵐ (d.rules (label j)).Mark

def StepSymmetry.act (s : StepSymmetry d) (r : State X Y n) : State X Y n :=
  (r.1 ∘ s.fine.symm, r.2 ∘ s.observation.symm)

def StepSymmetry.Valid (s : StepSymmetry d) : Prop :=
  (∀ x, d.block (s.fine x) = s.block (d.block x)) ∧
  (∀ y, d.obsBlock (s.observation y) = s.block (d.obsBlock y)) ∧
  (∀ j, (d.rules (s.label j)).patch = (d.rules j).patch.map s.block.toEmbedding ∧
    (d.rules (s.label j)).moving = (d.rules j).moving.map s.block.toEmbedding ∧
    MeasurePreserving (s.mark j) (d.rules j).reference (d.rules (s.label j)).reference) ∧
  (∀ r, r ∈ d.chart ↔ s.act d r ∈ d.chart) ∧
  (∀ r, r ∈ d.output ↔ s.act d r ∈ d.output) ∧
  (∀ r ∈ d.chart, d.energy (s.act d r) = d.energy r) ∧
  (∀ r x, d.cutoff (Sum.inl (s.fine x)) (s.act d r) = d.cutoff (Sum.inl x) r ∧
    d.cutoffPatch (Sum.inl (s.fine x)) = (d.cutoffPatch (Sum.inl x)).map s.block.toEmbedding) ∧
  (∀ r y, d.cutoff (Sum.inr (s.observation y)) (s.act d r) = d.cutoff (Sum.inr y) r ∧
    d.cutoffPatch (Sum.inr (s.observation y)) =
      (d.cutoffPatch (Sum.inr y)).map s.block.toEmbedding) ∧
  ∀ j r, (d.rules (s.label j)).pass (s.act d r) = (d.rules j).pass r ∧
    ∀ mark, (d.rules (s.label j)).fail (s.act d r, s.mark j mark) =
      (d.rules j).fail (r, mark) ∧
      (d.rules (s.label j)).map (s.mark j mark) (s.act d r) =
        s.act d ((d.rules j).map mark r)

end
end SigmaModel.Hist
