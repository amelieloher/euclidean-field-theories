module

public import SigmaModel.Statements.Moves.SupportedCounts
public import SigmaModel.Proofs.Moves.Potential.Initial
public import SigmaModel.Proofs.Moves.Retest.GraphDegree
public import SigmaModel.Proofs.Moves.Retest.RetestCount
public import SigmaModel.Proofs.Moves.EndCounts.Words

/-! # CompactInitialCounts (P2:L1600–1604, L1762–1767)

The failures of a supported word form a sequence of moves lowering the torus energy,
so `CompactInitialMoveCount` bounds them per centre. The retest charge and the degree
of the patch graph then bound the attempts per label.
-/

public section

namespace SigmaModel

open Compact MoveEndCounts

theorem CompactInitialCounts.proof : CompactInitialCounts.Stmt := by
  intro n hn kf c₀ hc₀ k D Λ
  obtain ⟨N₀, hcount⟩ := CompactInitialMoveCount.proof n hn kf c₀ hc₀
  refine ⟨N₀ * (2 * (4 * k) + 1) ^ 2, 1 + (1 + Λ * (8 * D + 4 * k + 1) ^ 2) *
    (2 * k + 1) ^ 2 * (N₀ * (2 * (4 * k) + 1) ^ 2), ?_⟩
  intro R _ hR rules hrules hΛ r _ word hw
  have hstep : ∀ i : Fin (word.filter failureAt).length,
      ∃ y ∈ (rules (getElem (word.filter failureAt) i.val i.isLt).1).moving,
        torusEnergy 1 (runState r ((word.filter failureAt).take (i.val + 1))).1 -
            torusEnergy 1 (runState r ((word.filter failureAt).take i.val)).1 ≤ -c₀ ∧
          ∀ z ∉ ball y kf, (runState r ((word.filter failureAt).take (i.val + 1))).1 z =
            (runState r ((word.filter failureAt).take i.val)).1 z := by
    intro i
    have hfail : failureAt (getElem (word.filter failureAt) i.val i.isLt) = true :=
      (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    have hsup := supportedWord_filter hw i
    simp only [Fin.getElem_fin] at hsup
    rw [← List.take_append_getElem i.isLt, runState_append_singleton]
    generalize runState r ((word.filter failureAt).take i.val) = z at hsup ⊢
    generalize getElem (word.filter failureAt) i.val i.isLt = a at hsup hfail ⊢
    obtain ⟨j, m⟩ := a
    cases m with
    | none => simp [failureAt] at hfail
    | some mark =>
      have hs : (z, mark) ∈ (rules j).support := hsup
      obtain ⟨_, _, _, hdesc, hloc⟩ := hrules j
      have hd := (hdesc z mark hs (Or.inl (Set.mem_univ _))).2.2
      obtain ⟨y, hy, hout⟩ := hloc z mark hs
      exact ⟨y, hy, hd, hout⟩
  choose y hy hdrop hout using hstep
  have hper := hcount R hR (word.filter failureAt).length
    (fun i => (runState r ((word.filter failureAt).take i.val)).1) y
    (fun i => ⟨hdrop i, hout i⟩)
  have htouch := touches_bound word k N₀ (fun j => (hrules j).2.1) y hy hper
  refine ⟨fun _ _ => Set.mem_univ _, htouch, fun hreset j => ?_,
    fun _ _ _ _ _ _ _ => Set.mem_univ _⟩
  exact retest_bound CompactRetestCount.proof CompactMoveGraphDegree.proof hR rules k D Λ _
    (fun j => ⟨(hrules j).1, (hrules j).2.1, (hrules j).2.2.1⟩) hΛ word hreset htouch j

end SigmaModel
