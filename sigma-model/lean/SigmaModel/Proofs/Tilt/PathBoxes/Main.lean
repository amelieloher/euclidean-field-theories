module

public import SigmaModel.Statements.Tilt.PathParts
public import SigmaModel.Proofs.Tilt.PathBoxes.Children

/-!
# `TiltPathBoxes`: the squares contain the paths (P2:L5698–5703)

The sets `pathBox` are closed under the steps of a path, ordinary or exceptional; hence a path
which starts in the square of the coarse level stays in the squares down to the fine level.
The hypothesis that the block maps of the chain are the grid indices is not needed, because
`componentChildren` is defined through the grid index.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel

theorem TiltPathBoxes.proof : TiltPathBoxes.Stmt := by
  intro s hs D _ ρ m d₀ lo hi _ hρ x B
  have hC : Closed D lo hi m B := by
    intro l hl
    let := (D.steps true l).order
    intro d y hy
    have hj : s.J - hi.val ≤ s.J - (l.val + 1) := by
      have h : l.succ ≤ hi := by
        simp only [stepsIn, Finset.mem_filter] at hl
        exact hl.2.2
      have h' : l.val + 1 ≤ hi.val := h
      omega
    refine ⟨fun z hz => ?_, fun A hA hm z hz => ?_⟩
    · refine PathBoxes.child_mem_pathBox s hs ρ m d₀ _ x l hj y hy z ?_
      rw [hz]
      simp [siteDist]
    · exact PathBoxes.child_mem_pathBox s hs ρ m d₀ _ x l hj y hy z
        ((hρ l hl y A hA z hz).trans (Nat.mul_le_mul_left _ hm))
  refine ⟨hC, fun γ hγ hstart k hlo hhi => ?_⟩
  revert hlo
  refine Fin.reverseInduction (motive := fun k => k ≤ hi → lo ≤ k → γ.1 k ∈ B k)
    (fun h _ => ?_) (fun l ih h hlo => ?_) k hhi
  · obtain rfl : hi = Fin.last s.J := le_antisymm (Fin.le_last _) h
    exact hstart
  · rcases h.eq_or_lt with h | h
    · rw [h]
      exact hstart
    have hsucc : l.succ ≤ hi := Fin.castSucc_lt_iff_succ_le.mp h
    have hl : l ∈ stepsIn s lo hi := by
      simp only [stepsIn, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hlo, hsucc⟩
    have hmem := ih hsucc (hlo.trans Fin.castSucc_lt_succ.le)
    let := (D.steps true l).order
    rcases hγ.1 l hl with ⟨-, hidx⟩ | ⟨hA, hm, hz⟩
    · exact (hC l hl _ hmem).1 _ hidx
    · exact (hC l hl _ hmem).2 _ hA hm _ hz

end SigmaModel
