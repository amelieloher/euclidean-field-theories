module

public import SigmaModel.Statements.Obs.Energy

/-! `SelectedGram` (L1239–L1242). -/

public section

namespace SigmaModel

/-- Restricting to the selected rows preserves the Gram entries at free sites. -/
theorem SelectedGram.proof : SelectedGram.Stmt := by
  intro ρ V _ E S D h x hx y _
  exact Finset.sum_subset (Finset.subset_univ S) fun r _ hr => by rw [h r hr x hx, zero_mul]

end SigmaModel
