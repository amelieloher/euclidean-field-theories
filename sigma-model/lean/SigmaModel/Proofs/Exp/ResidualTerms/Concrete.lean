module

public import SigmaModel.Proofs.Exp.ResidualTerms.Restriction
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-!
# Common index set for the residual inclusion-exclusion (L1604, L1621)

For a given raw block set, all restrictions of the free sites can be placed on its
one finite site carrier; the precision, covariance, and defect are then masked entries.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem blockOf_siteOf (g : StepGrid) (hg : g.IsLawful) (T : Periods G)
    (T' : Periods G') (hc : T.IsCoarse g T') (Y : G') (k : Lattice) (hk : k ∈ g.block) :
    T.blockOf g T' (T.siteOf g T' Y k) = Y := by
  let x := T.siteOf g T' Y k
  have he : T.proj (T.lift x - (g.mat *ᵥ T'.lift Y + k)) = 0 := by
    rw [map_sub, T.proj_lift]
    exact sub_self x
  obtain ⟨p, hp, hpeq⟩ := (hc _).mp he
  have hx : T.lift x = k + g.mat *ᵥ (T'.lift Y + p) := by
    rw [Matrix.mulVec_add, ← hpeq]
    abel
  change T'.proj (g.index (T.lift x)) = Y
  rw [hx, hg.index_add, (ObsFold.mem_block hg k).mp hk, zero_add, map_add, T'.proj_lift, hp,
    add_zero]

theorem mem_sitesOf_iff (g : StepGrid) (hg : g.IsLawful) (T : Periods G)
    (T' : Periods G') (hc : T.IsCoarse g T') (P : Finset G') (x : G) :
    x ∈ sitesOf g T T' P ↔ T.blockOf g T' x ∈ P := by
  constructor
  · intro hx
    obtain ⟨Y, hY, hmem⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hmem
    rw [← he, blockOf_siteOf g hg T T' hc Y k hk]
    exact hY
  · intro hx
    let Y := g.index (T.lift x)
    let k := T.lift x - g.mat *ᵥ Y
    have hsplit : k + g.mat *ᵥ Y = T.lift x := sub_add_cancel _ _
    have hk : k ∈ g.block := by
      apply (ObsFold.mem_block hg k).mpr
      have he := hg.index_add k Y
      rw [hsplit] at he
      change Y = g.index k + Y at he
      exact add_right_cancel (show g.index k + Y = 0 + Y by simpa using he.symm)
    have hd : T'.proj (T'.lift (T'.proj Y) - Y) = 0 := by
      rw [map_sub, T'.proj_lift, sub_self]
    have he : T.proj (g.mat *ᵥ (T'.lift (T'.proj Y) - Y)) = 0 :=
      (hc _).mpr ⟨_, hd, rfl⟩
    have he' : T.proj (g.mat *ᵥ T'.lift (T'.proj Y)) = T.proj (g.mat *ᵥ Y) := by
      rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at he
      exact he
    apply Finset.mem_biUnion.mpr
    refine ⟨T'.proj Y, hx, Finset.mem_image.mpr ⟨k, hk, ?_⟩⟩
    unfold Periods.siteOf
    rw [map_add, he', ← map_add, add_comm, hsplit, T.proj_lift]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem mem_freeIn_iff (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (P : Finset G') (x : G) :
    x ∈ X.freeIn s P ↔ x ∈ X.free s.B s.m ∧ X.T.blockOf X.g X.T' x ∈ P := by
  simp [StepOn.freeIn, StepOn.sites, mem_sitesOf_iff _ hg _ _ hc]

/-- The parent block of a free site in the full raw support. -/
noncomputable def blockIn (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (P : Finset G') (x : X.freeIn s P) : P :=
  ⟨X.T.blockOf X.g X.T' x, ((mem_freeIn_iff X s hg hc P x).mp x.property).2⟩

/-- The free sites of a subregion are exactly the full-support indices with retained parents. -/
noncomputable def freeInEquiv (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (P : Finset G') (R : Finset P) :
    X.freeIn s (R.image Subtype.val) ≃
      (Finset.univ.filter fun x : X.freeIn s P => blockIn X s hg hc P x ∈ R) where
  toFun x := by
    obtain ⟨hx, hy⟩ := (mem_freeIn_iff X s hg hc _ x).mp x.property
    have hp : X.T.blockOf X.g X.T' x ∈ P := by
      obtain ⟨Y, _, he⟩ := Finset.mem_image.mp hy
      exact he ▸ Y.property
    let y : X.freeIn s P := ⟨x, (mem_freeIn_iff X s hg hc _ x).mpr ⟨hx, hp⟩⟩
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    obtain ⟨Y, hY, he⟩ := Finset.mem_image.mp hy
    have h : blockIn X s hg hc P y = Y := Subtype.ext he.symm
    rwa [h]
  invFun x := by
    have hx := (mem_freeIn_iff X s hg hc P (x : X.freeIn s P)).mp x.val.property
    refine ⟨x.val.val, (mem_freeIn_iff X s hg hc _ _).mpr ⟨hx.1, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨blockIn X s hg hc P x, (Finset.mem_filter.mp x.property).2, rfl⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext (Subtype.ext rfl)

end SigmaModel.ResidualWalks
