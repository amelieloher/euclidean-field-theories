module

public import SigmaModel.Defs.Lift.Chords

/-! Local dependence of the full-block cutoff in LiftOneRange, L4020. -/

public section

namespace SigmaModel.LiftOneRange

/-- The patch chord array depends only on the spins in the selected complete blocks. -/
theorem patch_chords_congr (X : TorusChain) {n : ℕ} (g : StepGrid) (b b' : ℝ) (i : ℕ)
    (S : Finset (X.Grp (i + 1))) (q q' : Config (X.Grp i) n)
    (V V' : Config (X.Grp (i + 1)) n)
    (hq : Set.EqOn q q' (↑(X.liftBlockSites g i S) : Set (X.Grp i)))
    (hV : Set.EqOn V V' (↑S : Set (X.Grp (i + 1)))) :
    X.liftPatchChords g b b' i S q V = X.liftPatchChords g b b' i S q' V' := by
  classical
  funext e
  rcases e with e | e | x
  · unfold TorusChain.liftPatchChords
    dsimp only
    split_ifs with he
    · unfold TorusChain.liftFineChord Periods.diff
      rw [hq he.1, hq he.2]
    · rfl
  · unfold TorusChain.liftPatchChords
    dsimp only
    split_ifs with he
    · unfold TorusChain.liftFineChord Periods.diff
      rw [hV he.1, hV he.2]
    · rfl
  · unfold TorusChain.liftPatchChords
    dsimp only
    split_ifs with hx
    · have hp : (X.per i).blockOf g (X.per (i + 1)) x ∈ S := by
        simpa only [TorusChain.liftBlockSites, Finset.mem_filter, Finset.mem_univ,
          true_and] using hx
      unfold TorusChain.liftParentChord
      rw [hq hx, hV hp]
    · rfl

end SigmaModel.LiftOneRange
