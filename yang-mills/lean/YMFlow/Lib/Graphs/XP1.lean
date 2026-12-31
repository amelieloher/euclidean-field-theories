module

public import YMFlow.Paper.Defs.AppBGraph

/-!
# YMFlow.Lib.Graphs.XP1

Library subject `Graphs`: a shared declaration,
copied here unchanged except for its namespace. Source:

- `YMFlow.M3.Proofs.FieldEnergyS.GComb` (`sum_deg`)
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace YMFlow.Lib.Graphs

open YMFlow

variable {n m : ℕ}

/-- The degrees of the vertices of a vacuum graph add up to the number of slots. -/
theorem sum_deg (Γ : VacGraph n m) : ∑ v, Γ.deg v = m := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Γ.vert) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

end YMFlow.Lib.Graphs
