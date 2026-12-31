module

public import Phi44Eps.Statements.S6.ColourStatements
import Phi44Eps.Proofs.S6.Switching.Boundary

/-!
# The exchange along a path (paper, Step 2 of Lemma 6.7, line 1502)

The edges of a path from `v` to a tie change their colour. This is a bijection of the colourings, and it changes the sources of both colours at `v` and at the tie only.
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs

private theorem exchange_iff (a b s s' q : Prop) :
    ((a ↔ s ∧ ¬q ∨ q ∧ ¬s) ∧ (b ↔ s')) ↔ ((a ∧ ¬q ∨ q ∧ ¬a ↔ s) ∧ (b ∧ ¬q ∨ q ∧ ¬b ↔ s' ∧ ¬q ∨ q ∧ ¬s')) := by
  by_cases q <;> by_cases a <;> by_cases b <;> by_cases s <;> by_cases s' <;> simp [*]

/-- **The exchange along a path** (Step 2 of the proof of Lemma 6.7, line 1502). -/
theorem pathExchange : PathExchange.Stmt := by
  classical
  intro V _ _ n ties S S' v ⟨t, ht, htv⟩
  have hr : n.graph.Reachable v t := by simpa [Current.cluster] using htv
  obtain ⟨T, hT⟩ := exists_boundary_of_reachable hr
  unfold splitCount
  refine card_equiv (Equiv.addRight T) fun c => ?_
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, Equiv.coe_addRight]
  refine forall_congr' fun x => ?_
  split_ifs with hx
  · rw [symmDiff_assoc, symmDiff_comm {v} S']
  · have hxt : x ≠ t := fun h => hx (h ▸ ht)
    rw [sources_current_add, sources_current_add, hT]
    simp only [mem_symmDiff, mem_singleton, hxt, not_false_eq_true, and_true, false_and, or_false]
    exact exchange_iff _ _ _ _ _

end Phi44Eps.Proofs
