module

public import SigmaModel.Defs.Exp.Selections

/-! Edges retained at the anchor of a grouped logarithm term (RawUnitBonds, L1752, L2097). -/

public section

namespace SigmaModel

open Classical Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]

/-- An edge common to all primitive graphs with a nonzero anchor weight remains in the
graph of any nonzero grouped smooth term with that anchor. -/
theorem Selections.edge_mem_of_smoothPart_ne_zero (S : Selections 𝕜 n G Λ)
    (T : Periods G) (u : ℝ) (sel : Tuple (Finset Λ) → Prop)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (e : EdgeOf G)
    (he : ∀ l, S.anchor l o ≠ 0 → e ∈ T.bondsIn (S.supp l))
    (h : S.smoothPart T u sel o P E ≠ 0) : e ∈ E := by
  by_contra heE
  apply h
  funext V
  unfold Selections.smoothPart
  split
  · have hz (c : Tuple (Finset Λ)) : S.smoothSummand T sel o P E c V = 0 := by
      unfold Selections.smoothSummand
      split
      · rename_i hc
        have ha (i : Fin (c.1 + 1)) (l : Λ) (hl : l ∈ c.2 i) :
            S.anchor l o = 0 := by
          by_contra hn
          apply heE
          rw [← hc.2.2.2]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨l, hl, he l hn⟩⟩
        have hsum : (∑ i, ∑ l ∈ c.2 i, S.anchor l o) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero (ha i)
        simp [Selections.tupleAnchor, hsum]
      · rfl
    simp [hz]
  · rfl

end SigmaModel
