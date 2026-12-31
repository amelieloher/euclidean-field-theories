module

public import SigmaModel.Proofs.Hist.ObservationMatch.Labels
public import SigmaModel.Proofs.Hist.ObservationMatch.LiteralStencil

/-!
# The matched guard patch of a prescribed pass

P2:L1166 and P2:L1769.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch

namespace SigmaModel.HistoryObservationMatch

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l : ℕ} {m : Match A A' l}

theorem guard_match {j : g.TestLabel} {j' : g'.TestLabel} {r : ℕ}
    (hends : MatchedSets m.equiv (g.testEnds j) (g'.testEnds j'))
    (hl : l / 2 + 2 * r ≤ l)
    (h : g.guardPatch r j ⊆ neighbourhood A (l / 2) ∨
        g'.guardPatch r j' ⊆ neighbourhood A' (l / 2)) :
    g.guardPatch r j ⊆ neighbourhood A (l / 2) ∧
    g'.guardPatch r j' ⊆ neighbourhood A' (l / 2) ∧
    MatchedSets m.equiv (g.guardPatch r j) (g'.guardPatch r j') := by
  have ends (Z : neighbourhood A l) (hZ : Z.val ∈ g.testEnds j) :
      Z.val ∈ neighbourhood A (l / 2) := by
    rcases h with h | h
    · exact h (testEnds_subset_guard j r hZ)
    · exact (match_nbhd_iff m (by omega) Z).mpr
        (h (testEnds_subset_guard j' r ((hends.mem Z).mp hZ)))
  have ends' (Z' : g'.Y) (hZ' : Z' ∈ g'.testEnds j') : Z' ∈ neighbourhood A' (l / 2) := by
    let Z := m.equiv.symm ⟨Z', hends.right _ hZ'⟩
    have he : (m.equiv Z).val = Z' := by simp [Z]
    have hh : Z.val ∈ g.testEnds j := (hends.mem Z).mpr (by rwa [he])
    rw [← he]
    exact match_nbhd m (by omega) Z (ends Z hh)
  have guardLeft (Y : g.Y) (hY : Y ∈ g.guardPatch r j) : Y ∈ neighbourhood A l := by
    obtain ⟨Z, hZ, hY⟩ := Finset.mem_biUnion.mp hY
    exact mem_nbhd_of_mem_ball (ends ⟨Z, hends.left _ hZ⟩ hZ) hY hl
  have guardRight (Y : g'.Y) (hY : Y ∈ g'.guardPatch r j') : Y ∈ neighbourhood A' l := by
    obtain ⟨Z, hZ, hY⟩ := Finset.mem_biUnion.mp hY
    exact mem_nbhd_of_mem_ball (ends' Z hZ) hY hl
  have hh : MatchedSets m.equiv (g.guardPatch r j) (g'.guardPatch r j') := by
    refine ⟨guardLeft, guardRight, fun y => ?_⟩
    constructor
    · intro hy
      obtain ⟨Z, hZ, hy⟩ := Finset.mem_biUnion.mp hy
      let z : neighbourhood A l := ⟨Z, hends.left _ hZ⟩
      exact Finset.mem_biUnion.mpr ⟨_, (hends.mem z).mp hZ,
        (match_mem_ball_iff m z y (ends z hZ) hl).mp hy⟩
    · intro hy
      obtain ⟨Z, hZ, hy⟩ := Finset.mem_biUnion.mp hy
      let z := m.equiv.symm ⟨Z, hends.right _ hZ⟩
      have he : (m.equiv z).val = Z := by simp [z]
      have hz := (hends.mem z).mpr (show (m.equiv z).val ∈ g'.testEnds j' from he ▸ hZ)
      exact Finset.mem_biUnion.mpr ⟨_, hz, (match_mem_ball_iff m z y (ends z hz) hl).mpr
        (show (m.equiv y).val ∈ ball (m.equiv z).val r from he ▸ hy)⟩
  refine ⟨?_, ?_, hh⟩
  · intro Y hY
    rcases h with h | h
    · exact h hY
    · let y : neighbourhood A l := ⟨Y, guardLeft _ hY⟩
      exact (match_nbhd_iff m (by omega) y).mpr (h ((hh.mem y).mp hY))
  · intro Y' hY'
    rcases h with h | h
    · let y := m.equiv.symm ⟨Y', guardRight _ hY'⟩
      have hy : (m.equiv y).val = Y' := by simp [y]
      rw [← hy]
      exact match_nbhd m (by omega) y (h ((hh.mem y).mpr (by rwa [hy])))
    · exact h hY'

end SigmaModel.HistoryObservationMatch
