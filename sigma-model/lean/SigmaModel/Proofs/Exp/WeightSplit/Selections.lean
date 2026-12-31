module

public import SigmaModel.Statements.Exp.Local
public import SigmaModel.Proofs.Exp.Tests.SelectionTests

/-!
# Selection algebra for WeightSplit (L1485, L1501–L1505)

Disjoint support unions exclude conflicting labels and allow the output tests to be joined.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

open Classical in
theorem support_union (C D : Finset (StepLabel G G')) :
    supportUnion X.supp (C ∪ D) = supportUnion X.supp C ∪ supportUnion X.supp D := by
  ext x
  simp only [supportUnion, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨l, hl | hl, hx⟩
    · exact Or.inl ⟨l, hl, hx⟩
    · exact Or.inr ⟨l, hl, hx⟩
  · rintro (⟨l, hl, hx⟩ | ⟨l, hl, hx⟩)
    · exact ⟨l, Or.inl hl, hx⟩
    · exact ⟨l, Or.inr hl, hx⟩

omit [AddCommGroup G] [AddCommGroup G'] in
open Classical in
theorem pattern_union (C D : Finset (StepLabel G G')) :
    StepOn.patternOf (C ∪ D) = StepOn.patternOf C ∪ StepOn.patternOf D := by
  ext x
  simp only [StepOn.patternOf, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨l, hl | hl, hx⟩
    · exact Or.inl ⟨l, hl, hx⟩
    · exact Or.inr ⟨l, hl, hx⟩
  · rintro (⟨l, hl, hx⟩ | ⟨l, hl, hx⟩)
    · exact ⟨l, Or.inl hl, hx⟩
    · exact ⟨l, Or.inr hl, hx⟩

open Classical in
theorem labels_disjoint {C D : Finset (StepLabel G G')}
    (h : Disjoint (supportUnion X.supp C) (supportUnion X.supp D)) :
    Disjoint C D := by
  rw [Finset.disjoint_left]
  intro l hl hd
  obtain ⟨x, hx⟩ := (SelectionTests.proof 𝕜 n G G' X).1 l
  exact Finset.disjoint_left.mp h
    (Finset.mem_biUnion.mpr ⟨l, hl, hx⟩)
    (Finset.mem_biUnion.mpr ⟨l, hd, hx⟩)

open Classical in
theorem test_union {C D : Finset (StepLabel G G')} {V : Config G' n}
    (hC : X.selections.test X.T' X.u' V C)
    (hD : X.selections.test X.T' X.u' V D) :
    X.selections.test X.T' X.u' V (C ∪ D) := by
  simp only [Selections.test, Selections.outsOf, Selections.graph] at hC hD ⊢
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨l, hl, hfl⟩ := Finset.mem_biUnion.mp hf
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hC.1 f (Finset.mem_biUnion.mpr ⟨l, hl, hfl⟩)
    · exact hD.1 f (Finset.mem_biUnion.mpr ⟨l, hl, hfl⟩)
  · intro f hf hlong
    obtain ⟨l, hl, hfl⟩ := Finset.mem_biUnion.mp hf
    have h : f ∈ C.biUnion X.selections.outs ∨ f ∈ D.biUnion X.selections.outs := by
      rcases Finset.mem_union.mp hl with hl | hl
      · exact Or.inl (hC.2 f (Finset.mem_biUnion.mpr ⟨l, hl, hfl⟩) hlong)
      · exact Or.inr (hD.2 f (Finset.mem_biUnion.mpr ⟨l, hl, hfl⟩) hlong)
    rcases h with h | h
    · obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_left _ ha, hfa⟩
    · obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_right _ ha, hfa⟩

end SigmaModel.ExpWeightSplit
