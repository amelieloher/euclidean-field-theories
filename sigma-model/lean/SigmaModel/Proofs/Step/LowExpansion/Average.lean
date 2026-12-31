module

public import SigmaModel.Statements.Step.LowExpansionAssembly
public import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-! Block-average normalization in LowExpansionParts (L1901–L1902, L2040–L2048). -/

public section

namespace SigmaModel

open scoped Matrix

namespace LowExpansionAux

theorem avg_hasSum {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) (Y : Lattice) :
    HasSum (g.avg Y) 1 := by
  classical
  have hzero (x : Lattice) (hx : x ∉ g.block) : g.weight x = 0 := by
    have hi : g.index x ≠ 0 := fun h => hx ((ObsFold.mem_block hg.lawful x).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]
  have hmass : ∑ x ∈ g.block, g.weight x = 1 := by
    simp only [StepGrid.weight, ← Finset.sum_div]
    exact div_self hg.mass_pos.ne'
  have hs : HasSum g.weight 1 := by
    rw [← hmass]
    exact hasSum_sum_of_ne_finset_zero hzero
  let e : Lattice ≃ Lattice := Equiv.subRight (g.mat *ᵥ Y)
  exact e.hasSum_iff.mpr hs

end LowExpansionAux

end SigmaModel
