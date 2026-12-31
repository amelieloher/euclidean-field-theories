module

public import SigmaModel.Proofs.Lift.FlatCost.PolySupport
public import SigmaModel.Proofs.Obs.TorusStep.Grid
public import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-! Triangle estimates for kernels with one fine and one coarse index (L973–L982). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

/-- Fine translations in coarse units cost their length divided by the side. -/
theorem fine_triangle {g : StepGrid} (hg : g.IsLawful) (x y Y : Lattice) :
    g.centreDist x Y / g.side ≤ euclNorm (x-y) / g.side + g.centreDist y Y / g.side := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have h := LiftFlat.centreDist_add_le g y (x-y) Y
  rw [show y + (x-y) = x by abel] at h
  rw [← add_div]
  exact div_le_div_of_nonneg_right (h.trans_eq (add_comm _ _)) hs.le

/-- Coarse translations in coarse units cost the ordinary lattice distance. -/
theorem coarse_triangle {g : StepGrid} (hg : g.IsLawful) (x Y Z : Lattice) :
    g.centreDist x Z / g.side ≤ g.centreDist x Y / g.side + euclNorm (Y-Z) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have he := LiftFlat.centreDist_shift g (x - g.mat *ᵥ (Z-Y)) Y (Z-Y)
  rw [sub_add_cancel, show Y + (Z-Y) = Z by abel] at he
  have ht := LiftFlat.centreDist_add_le g x (-(g.mat *ᵥ (Z-Y))) Y
  rw [← sub_eq_add_neg, ← he, ObsTorus.euclNorm_neg, ObsTorus.norm_mat hg,
    show Z-Y = -(Y-Z) by abel, ObsTorus.euclNorm_neg] at ht
  apply (div_le_iff₀ hs).mpr
  rw [add_mul, div_mul_cancel₀ _ hs.ne', mul_comm (euclNorm _)]
  exact ht

/-- The distance between two coarse centres is bounded by the distances to the same fine site. -/
theorem coarse_pair_triangle {g : StepGrid} (hg : g.IsLawful) (x Y Z : Lattice) :
    euclNorm (Y-Z) ≤ g.centreDist x Y / g.side + g.centreDist x Z / g.side := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  let y : ℂ := ⟨g.centre Y 0, g.centre Y 1⟩
  let z : ℂ := ⟨g.centre Z 0, g.centre Z 1⟩
  let w : ℂ := ⟨x 0,x 1⟩
  have h := norm_add_le (y-w) (w-z)
  rw [sub_add_sub_cancel] at h
  have hy : ‖y - w‖ = g.centreDist x Y := by
    rw [← norm_neg, neg_sub]
    simp [y,w,Complex.norm_def,Complex.normSq_apply,StepGrid.centreDist,pow_two]
  have hz : ‖w - z‖ = g.centreDist x Z := by
    simp [z,w,Complex.norm_def,Complex.normSq_apply,StepGrid.centreDist,pow_two]
  have hdist : ‖y - z‖ = (g.side : ℝ) * euclNorm (Y-Z) := by
    simpa [y,z,Complex.norm_def,Complex.normSq_apply,pow_two] using
      (IndexSpread.proof g hg x x).2.2 Y Z
  rw [hy,hz,hdist] at h
  rw [← add_div, le_div_iff₀ hs, mul_comm (euclNorm _)]
  exact h

end SigmaModel.ObsEdgeMap
