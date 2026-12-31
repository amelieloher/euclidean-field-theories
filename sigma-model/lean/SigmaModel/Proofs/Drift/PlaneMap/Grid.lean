module

public import SigmaModel.Defs.Drift.Tensors
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-! The finite observation matrix in `DriftPlaneMap` is the folded grid average (L2250). -/

public section

open scoped Matrix

namespace SigmaModel.DriftPlaneMap

open ObsFold

theorem average_matrix_eq_fold {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] (g : StepGrid) (hg : g.IsLawful)
    (P : Periods X) (P' : Periods Y) :
    driftAverageMatrix g P P' = foldKernel P'.lift P.proj g.avg := by
  classical
  funext y x
  let W : Set Lattice := {v | P.proj v = x}
  let a := g.mat *ᵥ P'.lift y
  change (∑ k ∈ g.block, if P.proj (a + k) = x then g.weight k else 0) =
    ∑' z : W, g.avg (P'.lift y) z
  rw [tsum_subtype]
  let e : Lattice ≃ Lattice := Equiv.addLeft a
  rw [← e.tsum_eq (W.indicator (g.avg (P'.lift y)))]
  have he (k : Lattice) : W.indicator (g.avg (P'.lift y)) (e k) =
      if P.proj (a + k) = x then g.weight k else 0 := by
    have ha : g.avg (P'.lift y) (e k) = g.weight k := by simp [e, a, StepGrid.avg]
    by_cases hk : P.proj (a + k) = x
    · exact (Set.indicator_of_mem (show e k ∈ W from hk) _).trans
        (ha.trans (ite_eq_left hk).symm)
    · rw [Set.indicator_of_notMem (show e k ∉ W from hk), ite_eq_right hk]
  simp only [he]
  symm
  apply tsum_eq_sum
  intro k hk
  have hz : g.index k ≠ 0 := fun h => hk ((mem_block hg k).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hz]

theorem average_matrix_row_sum {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (P : Periods X) (P' : Periods Y) (y : Y) :
    ∑ x, driftAverageMatrix g P P' y x = 1 := by
  unfold driftAverageMatrix
  rw [Finset.sum_comm]
  simpa using FreeStep.weight_sum hg

theorem average_matrix_translate {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] {g : StepGrid}
    (P : Periods X) (P' : Periods Y) (hP : P.IsCoarse g P') (z : Lattice) (y : Y) (x : X) :
    driftAverageMatrix g P P' (y + P'.proj z) (x + P.proj (g.mat *ᵥ z)) =
      driftAverageMatrix g P P' y x := by
  have hzero : P'.proj (P'.lift (y + P'.proj z) - (P'.lift y + z)) = 0 := by
    rw [map_sub, map_add, P'.proj_lift, P'.proj_lift, sub_self]
  have hf := (hP _).mpr ⟨_, hzero, rfl⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, map_sub, map_add, sub_eq_zero] at hf
  have hs (k : Lattice) :
      P.siteOf g P' (y + P'.proj z) k = P.siteOf g P' y k + P.proj (g.mat *ᵥ z) := by
    simp only [Periods.siteOf, map_add, hf]
    abel
  simp only [driftAverageMatrix, hs, add_left_inj]

end SigmaModel.DriftPlaneMap
