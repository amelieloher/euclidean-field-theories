module

public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Tilt.SharedCompare.Run

/-!
# `TiltSharedCompare` (P2:L5683–5692) from `TiltRuleLipschitz`
If the two runs on the closed neighbourhood of `A` do not split, they make the same attempts.
Then the discrepancy of a block in a patch around `A` grows by at most the Lipschitz constant of
a product of moves, and this block with its children is part of the discrepancy near `A`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

namespace TiltSharedCompare

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  (d : StepData g.X g.Y g.Y g.TestLabel n)

/-- The observation of a block in a patch around `A` differs by at most the sum of the chords of
the block, and the children and the observation of that block enter the discrepancy. -/
theorem edist_le_of_block (hblock : d.block = g.index) (hobs : d.obsBlock = id)
    {A : Finset g.TestLabel} {y : g.Y} (hy : y ∈ componentPatch d A)
    (r r' q q' : State g.X g.Y n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ z ∈ Finset.univ.filter (fun z : g.X ⊕ g.Y => d.blockOf z ∈ ({y} : Finset g.Y)),
          dist (joinState q z) (joinState q' z) ≤
        C * ∑ z ∈ Finset.univ.filter (fun z : g.X ⊕ g.Y => d.blockOf z ∈ ({y} : Finset g.Y)),
          dist (joinState r z) (joinState r' z)) :
    edist (q.2 y) (q'.2 y) ≤ ENNReal.ofReal C * discrepancy d A r r' := by
  have hobsy : ∀ z : g.Y, d.obsBlock z = z := fun z => congrFun hobs z
  have h₁ : dist (q.2 y) (q'.2 y) ≤
      ∑ z ∈ Finset.univ.filter (fun z : g.X ⊕ g.Y => d.blockOf z ∈ ({y} : Finset g.Y)),
        dist (joinState q z) (joinState q' z) :=
    Finset.single_le_sum (f := fun z => dist (joinState q z) (joinState q' z))
      (fun _ _ => dist_nonneg) (a := Sum.inr y)
      (by simp [StepData.blockOf, hobsy])
  -- the sum of the block is part of the discrepancy
  have h₂ : ∑ z ∈ Finset.univ.filter (fun z : g.X ⊕ g.Y => d.blockOf z ∈ ({y} : Finset g.Y)),
        dist (joinState r z) (joinState r' z) ≤
      ∑ x ∈ componentChildren d A, dist (r.1 x) (r'.1 x) +
        ∑ z ∈ componentPatch d A, dist (r.2 z) (r'.2 z) := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => dist_nonneg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, StepData.blockOf, Sum.elim_inl,
        Finset.mem_singleton, hblock] at hx
      simpa only [componentChildren, Finset.mem_filter, Finset.mem_univ, true_and, hx] using hy
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => dist_nonneg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, StepData.blockOf, Sum.elim_inr,
        Finset.mem_singleton, hobsy] at hz
      exact hz ▸ hy
  have h₃ : ENNReal.ofReal (∑ x ∈ componentChildren d A, dist (r.1 x) (r'.1 x) +
      ∑ z ∈ componentPatch d A, dist (r.2 z) (r'.2 z)) = discrepancy d A r r' := by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => dist_nonneg)
        (Finset.sum_nonneg fun _ _ => dist_nonneg),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
    simp only [discrepancy, edist_dist]
  rw [edist_dist, ← h₃, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h₁.trans (h.trans (mul_le_mul_of_nonneg_left h₂ hC)))

end TiltSharedCompare

/-- The comparison of the two shared runs (P2:L5683–5692), from the Lipschitz bounds of products
of moves. -/
theorem TiltSharedCompare.proof_of (hLip : TiltRuleLipschitz.Stmt) :
    TiltSharedCompare.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcP
  obtain ⟨C', hC', hL⟩ := hLip n hn C P c₀ cPath hC hc₀ hcP
  refine ⟨C', hC', fun g hg _ d hd hs hblock hobs Ω out differ hsupp hagree ω r hr r' _ A _ => ?_⟩
  intro S l hF _
  by_cases hsplit : ((r,r'),ω) ∈ splitEvent d out differ A
  · exact Or.inl hsplit
  refine Or.inr fun y hy => ?_
  have hsame : l r' = l r :=
    (TiltSharedCompare.sharedRun_eq d out differ S ω hagree r r' d.budget
      (TiltSharedCompare.not_differsAt d out differ ω A r r' hsplit hF) d.budget le_rfl).symm
  rw [hsame]
  refine TiltSharedCompare.edist_le_of_block d hblock hobs hy r r' _ _
    (zero_le_one.trans hC') ?_
  exact (hL g.coarse hg.1 g.X g.Y g.TestLabel d hd hs).2 r hr (l r)
    (TiltSharedCompare.supportedWord_sharedRun d out S ω hsupp r d.budget) r' y

end SigmaModel
