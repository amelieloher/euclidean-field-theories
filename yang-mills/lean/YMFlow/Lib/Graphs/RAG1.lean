module

public import YMFlow.Paper.Defs.AppBGraph

/-!
# YMFlow.Lib.Graphs.RAG1

Library subject `Graphs`: a shared declaration,
copied here unchanged except for its namespace. Source:

- `YMFlow.M3.Proofs.FieldEnergyS.SymO` (`slotE`)
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace YMFlow.Lib.Graphs

open YMFlow

section Graph

variable {n q : ℕ} (Γ : VacGraph n q)

/-- The slots, vertex by vertex. -/
def slotE : (Σ v, Fin (Γ.deg v)) ≃ Fin q := Equiv.ofBijective (fun p => Γ.slots p.1 p.2) <| by
  have hm : ∀ v r, Γ.vert (Γ.slots v r) = v := fun v r => by
    have := Finset.orderEmbOfFin_mem (Finset.univ.filter fun s => Γ.vert s = v) rfl r
    exact (Finset.mem_filter.1 this).2
  constructor
  · rintro ⟨v, r⟩ ⟨v', r'⟩ h
    obtain rfl : v = v' := by rw [← hm v r, ← hm v' r']; exact congrArg _ h
    exact congrArg _ ((Finset.orderEmbOfFin _ rfl).injective h)
  · intro s
    have h1 : s ∈ Set.range ((Finset.univ.filter fun s' => Γ.vert s' = Γ.vert s).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; simp
    obtain ⟨r, hr⟩ := h1
    exact ⟨⟨Γ.vert s, r⟩, hr⟩

end Graph

end YMFlow.Lib.Graphs
