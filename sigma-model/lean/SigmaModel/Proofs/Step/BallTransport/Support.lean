module

public import SigmaModel.Defs.Exp.Selections

/-! Support of the grouped smooth terms used in LowBallTransport (L2008–L2010, L2112). -/

public section

namespace SigmaModel

open Bg.Polymer
open scoped Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
  {S : Selections 𝕜 n G Λ} {T : Periods G}

/-- A tuple graph uses only sites in the tuple support. -/
theorem Selections.tupleGraph_sites_subset (c : Tuple (Finset Λ)) :
    T.sites (S.tupleGraphOf T c) ⊆ S.tupleSupp c := by
  intro x hx
  simp only [Periods.sites, Selections.tupleGraphOf, Selections.graph, Finset.mem_union,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, Selections.tupleSupp,
    tupleSupport, Selections.support, supportUnion] at hx ⊢
  rcases hx with ⟨e, ⟨i, l, hl, he⟩, rfl⟩ | ⟨e, ⟨i, l, hl, he⟩, rfl⟩
  · exact ⟨i, l, hl, (by simpa [Periods.bondsIn] using he : e.1 ∈ S.supp l ∧
        T.tip e ∈ S.supp l).1⟩
  · exact ⟨i, l, hl, (by simpa [Periods.bondsIn] using he : e.1 ∈ S.supp l ∧
        T.tip e ∈ S.supp l).2⟩

/-- A grouped smooth term vanishes unless the anchor and graph lie in its support. -/
theorem Selections.smoothPart_zero_of_invalid
    (ha : ∀ l o, S.anchor l o ≠ 0 → o ∈ S.supp l)
    (u : ℝ) (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G)
    (E : Finset (EdgeOf G)) (V : Config G n)
    (h : ¬ (o ∈ P ∧ T.sites E ⊆ P)) :
    S.smoothPart T u sel o P E V = 0 := by
  unfold Selections.smoothPart
  split
  · have hz (c : Tuple (Finset Λ)) : S.smoothSummand T sel o P E c V = 0 := by
      unfold Selections.smoothSummand
      split
      · rename_i hc
        have hsites : T.sites E ⊆ P := by
          rw [← hc.2.2.1, ← hc.2.2.2]
          exact Selections.tupleGraph_sites_subset c
        have ho : o ∉ S.tupleSupp c := by
          rw [hc.2.2.1]
          exact fun ho => h ⟨ho, hsites⟩
        have hanchor (i : Fin (c.1 + 1)) (l : Λ) (hl : l ∈ c.2 i) :
            S.anchor l o = 0 := by
          by_contra hn
          exact ho (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨l, hl, ha l o hn⟩⟩)
        have hsum : (∑ i, ∑ l ∈ c.2 i, S.anchor l o) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero (hanchor i)
        simp [Selections.tupleAnchor, hsum]
      · rfl
    simp [hz]
  · rfl

end SigmaModel
