module

public import SigmaModel.Proofs.Step.LowExpansion.PolySupport
public import SigmaModel.Proofs.Exp.PolynomialTerms.Graph

/-! Endpoint locality for an individual polynomial term (paper L1467, L1642–L1646, L2112). -/

public section

namespace SigmaModel.TorusWeightsProof

open Classical

/-- A polynomial term depends only on its anchor and the vertices of its retained graph. -/
theorem polyTermOn_eq_of_graph {n k : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin k → Site 0 0 × Site 0 0) (o : Site 0 0) (q q' : Config (Site 0 0) n)
    (ho : q o = q' o) (hQ : ∀ z ∈ bondSites (polyGraphOn sym r o), q z = q' z) :
    polyTermOn sym r o q = polyTermOn sym r o q' := by
  have hAt (d : Site 0 0) (hd : pathBonds o d ⊆ polyGraphOn sym r o) :
      q (o + d) = q' (o + d) := by
    rcases LowExpansionAux.path_endpoint o d with he | ⟨e, he, hed | hed⟩
    · rw [he, ho]
    · rw [hed]
      exact hQ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hd he)))
    · rw [hed]
      exact hQ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Bond.tip (hd he)))
  have hunit (i : Fin 2) :
      q (o + step 0 0 i) = q' (o + step 0 0 i) ∧
      q (o - step 0 0 i) = q' (o - step 0 0 i) := by
    constructor
    · apply hAt
      intro e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ he⟩)
    · rw [sub_eq_add_neg]
      apply hAt
      intro e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_union_right _ he⟩)
  unfold polyTermOn
  change (∑ g ∈ sym, _) / _ - _ = _
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.prod_congr rfl
    intro i _
    have hp : pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2) ⊆
        polyGraphOn sym r o := fun e he => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩⟩)
    have h₁ := hAt _ (fun e he => hp (Finset.mem_union_left _ he))
    have h₂ := hAt _ (fun e he => hp (Finset.mem_union_right _ he))
    change inner ℝ (tangAt q o (o + sqMap g (r i).1))
      (tangAt q o (o + sqMap g (r i).2)) =
        inner ℝ (tangAt q' o (o + sqMap g (r i).1))
          (tangAt q' o (o + sqMap g (r i).2))
    simp only [tangAt, ho, h₁, h₂]
  · split
    · congr 1
      unfold unitSquare
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [tangAt, ho, (hunit i).1, (hunit i).2]
    · rfl

end SigmaModel.TorusWeightsProof
