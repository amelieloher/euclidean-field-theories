module

public import SigmaModel.Defs.Loc.Chords
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-! Telescoping coarse spatial chords along coordinate paths (L3090–L3094). -/

public section

namespace SigmaModel.LocChordWindow

open Bg Bg.PathGeometry

theorem pathChord {t w : ℕ} [NeZero t] [NeZero w] {n : ℕ}
    (q : Config (Site t w) n) (x y : Site t w) :
    ‖(q y : Amb n) - q x‖ ≤ ∑ j, ‖(Periods.square t w).diff q (pathBond x y j)‖ := by
  let f : Site t w → Amb n := fun z => q z
  change ‖f y - f x‖ ≤ _
  rw [← sum_pathIncrement f x y]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hstep (k : Fin 2) : (Periods.square t w).step k = step t w k := by
    fin_cases k <;> simp [Periods.step, Periods.square, unitStep, step]
  simp only [pathIncrement, Periods.diff, Periods.tip, hstep]
  split
  · rfl
  · rw [norm_neg]

end SigmaModel.LocChordWindow
