module

public import SigmaModel.Proofs.Count.TransferCover.FiniteJoin

/-! Uniform cardinality of the finite mask-change join fibers (L7028, L7071). -/

public section

namespace SigmaModel

open Classical Bg.Polymer Finset

/-- A support map that is injective has only finitely many mask-change keys
inside any finite region. -/
theorem joinCover_finite_supports_of_injective {G I : Type} (supp : I → Finset G)
    (hi : Function.Injective supp) (P : Finset G) : {l | supp l ⊆ P}.Finite := by
  classical
  have h : {l | supp l ⊆ P} ⊆ supp ⁻¹' (P.powerset : Set (Finset G)) := by
    intro l hl
    exact Finset.mem_powerset.mpr hl
  exact ((P.powerset.finite_toSet).preimage hi.injOn).subset h

/-- The number of factors and the number of possible joined members are
bounded by the cardinalities of the output support and assigned bond set. -/
theorem joinCover_fiber_card_le {G I : Type} (supp : I → Finset G)
    (hi : Function.Injective supp) (P : Finset G) (J : Finset (EdgeOf G)) :
    let T := (joinCover_finite_fiber supp
      (joinCover_finite_supports_of_injective supp hi) P J).toFinset
    let D := 2 ^ P.card + 2 ^ (P.card + J.card)
    T.card ≤ 2 ^ D ∧ ∀ E ∈ T, E.card ≤ D := by
  classical
  intro T D
  let A := (joinCover_finite_supports_of_injective supp hi P).toFinset
  let B := P.powerset ×ˢ J.powerset
  let C := A.disjSum B
  have hA : A.card ≤ 2 ^ P.card := by
    have hsub : A.image supp ⊆ P.powerset := by
      intro k hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_powerset.mpr ((Set.Finite.mem_toFinset
        (joinCover_finite_supports_of_injective supp hi P)).mp hl)
    rw [← Finset.card_image_of_injective _ hi]
    simpa only [Finset.card_powerset] using Finset.card_le_card hsub
  have hC : C.card ≤ D := by
    simp only [C, Finset.card_disjSum, B, Finset.card_product, Finset.card_powerset, ← pow_add, D]
    exact Nat.add_le_add_right hA _
  have hsub (E : Finset (I ⊕ Selections.CorrKey G)) (hE : E ∈ T) : E ⊆ C := by
    have hk := (Set.Finite.mem_toFinset (joinCover_finite_fiber supp
      (joinCover_finite_supports_of_injective supp hi) P J)).mp hE
    intro x hx
    have hP : Sum.elim supp Prod.fst x ⊆ P := by
      intro y hy
      rw [← hk.1]
      exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
    cases x with
    | inl l =>
      exact Finset.mem_disjSum.mpr (Or.inl ⟨l,
        (Set.Finite.mem_toFinset (joinCover_finite_supports_of_injective supp hi P)).mpr hP, rfl⟩)
    | inr a =>
      have hJ : a.2 ⊆ J := by
        intro e he
        rw [← hk.2]
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_toRight.mpr hx, he⟩
      exact Finset.mem_disjSum.mpr (Or.inr ⟨a, Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hP, Finset.mem_powerset.mpr hJ⟩, rfl⟩)
  refine ⟨?_, fun E hE => (Finset.card_le_card (hsub E hE)).trans hC⟩
  have hp : T ⊆ C.powerset := fun E hE => Finset.mem_powerset.mpr (hsub E hE)
  refine (Finset.card_le_card hp).trans ?_
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) hC

end SigmaModel
