module

public import SigmaModel.Statements.Stable.Lines

/-!
# Stability implies real longitudinal roots

`RotorStableAxis.Stmt`, L6406 and L6412.

-/

public section

open MvPolynomial

namespace SigmaModel

theorem RotorStableAxis.proof : RotorStableAxis.Stmt := by
  intro d V p hp x s hs
  have upper (w : ℂ) (hw : 0 < w.im) :
      aeval (fun j => (x j : ℂ) + w * (rotorAxis V d j : ℂ)) p ≠ 0 := by
    refine hp _ fun i => ?_
    simp [rotorAxis, Fin.succ_ne_zero, hw, pow_pos hw]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · refine upper (starRingEnd ℂ s) (by simpa using h) ?_
    have hc := congrArg (starRingEnd ℂ) hs
    rw [map_zero, aeval_def, eval₂_eq_eval_map] at hc
    rw [aeval_def, eval₂_eq_eval_map, ← hc, ← eval₂_id, ← eval₂_id, hom_eval₂]
    simp only [eval₂_map]
    congr 1
    · ext r
      simp
    · funext j
      simp
  · exact upper s h hs

end SigmaModel
