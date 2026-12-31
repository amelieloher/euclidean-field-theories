module

public import SigmaModel.Proofs.Obs.EdgeMap.Differences

/-! Support of finite differences of the block weight (L980–L982). -/

public section

namespace SigmaModel.ObsEdgeMap

/-- One coordinate may be used to express a support restriction on a lattice difference. -/
theorem latticeDiff_outside (ds : List (Fin 2)) (w : Lattice → ℝ)
    (R : ℤ) (i : Fin 2) (hw : ∀ x, R < |x i| → w x = 0) (x : Lattice)
    (hx : R + (ds.length : ℤ) < |x i|) : latticeDiff ds w x = 0 := by
  induction ds generalizing w R with
  | nil => exact hw x (by simpa using hx)
  | cons μ ds ih =>
    apply ih (fun y => w (y + unitStep μ) - w y) (R + 1)
    · intro y hy
      have hstep : |unitStep μ i| ≤ 1 := by
        by_cases h : μ = i
        · subst μ; simp [unitStep]
        · simp [unitStep, Pi.single_eq_of_ne (Ne.symm h)]
      have ht : |y i| ≤ |(y + unitStep μ) i| + 1 := by
        have hh := abs_sub ((y + unitStep μ) i) (unitStep μ i)
        simp only [Pi.add_apply, add_sub_cancel_right] at hh
        rw [Pi.add_apply]
        omega
      rw [hw y (by omega), hw (y + unitStep μ) (by omega), sub_self]
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hx
      omega

/-- A difference of a block weight vanishes outside the enlarged coordinate box. -/
theorem weightDiff_outside {g : StepGrid} (hg : g.IsLawful) (ds : List (Fin 2))
    (x : Lattice) (i : Fin 2) (hx : 2 * (g.side : ℤ) + ds.length < |x i|) :
    latticeDiff ds g.weight x = 0 := by
  apply latticeDiff_outside ds g.weight (2 * (g.side : ℤ)) i _ x hx
  intro y hy
  have hb : y ∉ g.block := fun h => (not_lt_of_ge (ObsGrid.site_coord_abs_le hg h i)) hy
  have hi : g.index y ≠ 0 := fun h => hb ((ObsGrid.mem_block_iff_index hg y).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hi]

end SigmaModel.ObsEdgeMap
