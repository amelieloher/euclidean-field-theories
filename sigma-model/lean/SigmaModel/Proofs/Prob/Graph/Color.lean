module

public import SigmaModel.Statements.Prob.Graph

/-!
# Greedy graph colouring

Proves `ProbGraphColor.Stmt` (P2:L4754, L5565–5568, L5763).

-/

public section

namespace SigmaModel

theorem ProbGraphColor.proof : ProbGraphColor.Stmt := by
  classical
  intro V _ G _ d hd
  have key : ∀ s : Finset V, ∃ c : V → Fin (d + 1),
      ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → c v ≠ c w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      have hcard : ((G.neighborFinset a).image c).card < Fintype.card (Fin (d + 1)) := by
        rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le (Finset.card_image_le.trans (by simpa using hd a))
      obtain ⟨k, hk⟩ : ∃ k, k ∉ (G.neighborFinset a).image c := by
        by_contra h
        push Not at h
        rw [Finset.eq_univ_iff_forall.mpr h] at hcard
        simp at hcard
      have hk' : ∀ w, G.Adj a w → c w ≠ k := fun w hw h =>
        hk (Finset.mem_image.mpr ⟨w, by simpa using hw, h⟩)
      refine ⟨Function.update c a k, ?_⟩
      intro v hv w hw hvw
      rcases Finset.mem_insert.mp hv with rfl | hvs <;>
        rcases Finset.mem_insert.mp hw with rfl | hws
      · exact absurd hvw G.irrefl
      · rw [Function.update_self, Function.update_of_ne (by intro h; exact ha (h ▸ hws))]
        exact (hk' w hvw).symm
      · rw [Function.update_self, Function.update_of_ne (by intro h; exact ha (h ▸ hvs))]
        exact hk' v hvw.symm
      · rw [Function.update_of_ne (by intro h; exact ha (h ▸ hvs)),
          Function.update_of_ne (by intro h; exact ha (h ▸ hws))]
        exact hc v hvs w hws hvw
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨SimpleGraph.Coloring.mk c fun {v w} h =>
    hc v (Finset.mem_univ _) w (Finset.mem_univ _) h⟩

end SigmaModel
