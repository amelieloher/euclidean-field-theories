module

public import SigmaModel.Proofs.Step.LowExpansion.WindowGeometry

/-! Blocks whose full walk window is contained in the common-pole ball (L2040–L2055). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

@[expose] noncomputable def matrixBlocks (X₀ : StepData) (Y : Lattice) : Finset Lattice :=
  (Periods.plane.ball X₀.M' Y).filter fun z =>
    wide X₀.g Periods.plane X₀.M 20 {z} ⊆ Periods.plane.ball X₀.M' Y

/-- The plane specialization of the powerset test, with its concrete decidable instances. -/
theorem retained_filter_eq (X₀ : StepData) (Y : Lattice)
    (hY : wide X₀.g Periods.plane X₀.M 20 {Y} ⊆ Periods.plane.ball X₀.M' Y) :
    (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
      wide X₀.g Periods.plane X₀.M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y) =
      (matrixBlocks X₀ Y).powerset := by
  ext P
  simp only [Finset.mem_filter,Finset.mem_powerset,matrixBlocks]
  constructor
  · rintro ⟨hP,hW⟩ y hy
    simp only [Finset.mem_filter]
    refine ⟨hP hy,?_⟩
    intro x hx
    simp only [wide,Finset.mem_biUnion,Finset.mem_singleton] at hx
    obtain ⟨z,rfl,hzx⟩ := hx
    apply hW
    simp only [wide,Finset.mem_biUnion,Finset.mem_insert]
    exact ⟨_,Or.inr hy,hzx⟩
  · intro hP
    refine ⟨fun y hy => ?_,?_⟩
    · have hh := hP hy
      simp only [Finset.mem_filter] at hh
      exact hh.1
    · intro x hx
      simp only [wide,Finset.mem_biUnion,Finset.mem_insert] at hx
      obtain ⟨y,hy,hxy⟩ := hx
      rcases hy with rfl | hy
      · apply hY
        simp only [wide,Finset.mem_biUnion,Finset.mem_singleton]
        exact ⟨_,rfl,hxy⟩
      · have hh := hP hy
        simp only [Finset.mem_filter] at hh
        apply hh.2
        simp only [wide,Finset.mem_biUnion,Finset.mem_singleton]
        exact ⟨y,rfl,hxy⟩

end SigmaModel.LowExpansionAux

