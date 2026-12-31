module

public import SigmaModel.Proofs.Exp.ResidualTerms.Grouping

/-!
# The raw-support subtype in the inclusion-exclusion (L1621)

The coefficient at the full finite subtype of a raw block set is exactly the
literal sum over its powerset in the definition of the residual exponent.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical

variable {G : Type}

/-- Mapping a subset of the subtype back to the original carrier preserves its cardinality. -/
theorem coefficient_full (P : Finset G) (f : Finset G → ℝ) :
    coefficient (fun R : Finset P => f (R.image Subtype.val)) Finset.univ =
      ∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card * f R := by
  unfold coefficient
  rw [Finset.powerset_univ]
  refine Finset.sum_nbij' (fun R : Finset P => R.image Subtype.val)
    (fun R : Finset G => R.subtype (· ∈ P)) ?_ ?_ ?_ ?_ ?_
  · intro R _
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact v.property
  · intro R _
    exact Finset.mem_univ _
  · intro R _
    ext x
    simp
  · intro R hR
    have hsub := Finset.mem_powerset.mp hR
    ext x
    simp only [Finset.mem_image, Finset.mem_subtype]
    exact ⟨fun ⟨v, hv, he⟩ => he ▸ hv, fun hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
  · intro R _
    congr 2
    have hsub : R.image Subtype.val ⊆ P := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact v.property
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective,
      Fintype.card_coe]

end SigmaModel.ResidualWalks
