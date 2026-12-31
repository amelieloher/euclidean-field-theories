module

public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Sum.Basic
public import YMFlow.Lib.Graphs.RAG1
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Paper.Defs.AppBLat

/-! # Slots of the joint space and of vacuum graphs

Copied unchanged except for the namespace and `private`. -/

@[expose] public section
noncomputable section

namespace YMFlow.Lib.Graphs

section
-- from YMFlow.M3.Proofs.Compare.sJ (YMFlow.M3.Proofs.Compare.Native)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward
variable {N : ℕ}
/-- The slot of a joint field label. -/
def sJ (i : JLab N) : JSlot N := (.inl i.1, i.2)

end

section
-- from YMFlow.M3.Proofs.Compare.sP (YMFlow.M3.Proofs.Compare.Native)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward
variable {N : ℕ}
/-- The slot of a gauge label. -/
def sP (φ : GLab N) : JSlot N := (.inr φ.1, φ.2)

end

section
-- from YMFlow.M3.Proofs.Compare.sJ_inj (YMFlow.M3.Proofs.Compare.Native)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward
variable {N : ℕ}
theorem sJ_inj : Function.Injective (sJ (N := N)) := fun i j h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Sum.inl_injective h1) h2

end

section
-- from YMFlow.M3.Proofs.Compare.sP_inj (YMFlow.M3.Proofs.Compare.Native)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward
variable {N : ℕ}
theorem sP_inj : Function.Injective (sP (N := N)) := fun i j h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Sum.inr_injective h1) h2

end

section
-- from YMFlow.M3.Proofs.Graphs.vert_slots (YMFlow.M3.Proofs.Graphs.GraphT)
open YMFlow YMFlow.Lib.Ward
open scoped Classical
variable {n m : ℕ} {Λ : Type}
theorem vert_slots (Γ : VacGraph n m) (v : Fin n) (r : Fin (Γ.deg v)) : Γ.vert (Γ.slots v r) = v :=
  (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (Finset.univ.filter fun s => Γ.vert s = v) rfl r)).2

end

end YMFlow.Lib.Graphs
