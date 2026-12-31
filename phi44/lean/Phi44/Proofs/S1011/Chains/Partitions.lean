module

public import Phi44.Statements.Foundations.Fnd.Cumulants

/-! A connected partition with only one non-singleton group has a member of
that group in every part (paper line 3519). -/

open Finset

namespace Phi44.Proofs

/-- Each part meets the designated group if every other group has at most one variable. -/
public theorem chains_connected_part {n l : ℕ} (β : Fin n → Fin l) (g₀ : Fin l)
    (hβ : ∀ i j, β i = β j → β i ≠ g₀ → i = j)
    (π : Finpartition (univ : Finset (Fin n))) (hπ : ConnectsGroups β π)
    {P : Finset (Fin n)} (hP : P ∈ π.parts) : ∃ i ∈ P, β i = g₀ := by
  classical
  by_contra! h
  let G := P.image β
  have hc : ∀ Q ∈ π.parts, (∀ i ∈ Q, β i ∈ G) ∨ ∀ i ∈ Q, β i ∉ G := by
    intro Q hQ
    by_cases hQP : Q = P
    · subst Q
      exact Or.inl fun i hi => mem_image_of_mem β hi
    · right
      intro i hi hmem
      obtain ⟨j, hj, hjβ⟩ := mem_image.mp hmem
      have hji := hβ j i hjβ (h j hj)
      subst j
      exact Finset.disjoint_left.mp (π.disjoint hP hQ (Ne.symm hQP)) hj hi
  rcases hπ G hc with he | he
  · obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hP
    have hh := mem_image_of_mem β hi
    change β i ∈ G at hh
    rw [he] at hh
    exact notMem_empty _ hh
  · obtain ⟨i, hi, hi₀⟩ := mem_image.mp (show g₀ ∈ G by rw [he]; exact mem_univ _)
    exact h i hi hi₀

/-- The number of parts of a connected partition is bounded by the size of the designated group. -/
public theorem chains_connected_card_parts {n l : ℕ} (β : Fin n → Fin l) (g₀ : Fin l)
    (hβ : ∀ i j, β i = β j → β i ≠ g₀ → i = j)
    (π : Finpartition (univ : Finset (Fin n))) (hπ : ConnectsGroups β π) :
    π.parts.card ≤ (univ.filter fun i => β i = g₀).card := by
  classical
  choose i hi hi₀ using fun (P : π.parts) => chains_connected_part β g₀ hβ π hπ P.property
  let j (P : π.parts) : (univ.filter fun i => β i = g₀) :=
    ⟨i P, mem_filter.mpr ⟨mem_univ _, hi₀ P⟩⟩
  have hj : Function.Injective j := by
    intro P Q hPQ
    apply Subtype.ext
    by_contra hne
    have hh := Finset.disjoint_left.mp (π.disjoint P.property Q.property hne)
    apply hh (hi P)
    have he : i P = i Q := congrArg Subtype.val hPQ
    rw [he]
    exact hi Q
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective j hj

end Phi44.Proofs
