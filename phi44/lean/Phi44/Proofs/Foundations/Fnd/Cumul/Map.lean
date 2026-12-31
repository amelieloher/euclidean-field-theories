module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Mathlib.Data.Finset.Preimage

/-! Transporting partition sums to the image of the index set. -/

open Finset

namespace Phi44.Proofs

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ) {s : Finset ι}

private def mapPartition (P : Finpartition s) : Finpartition (s.map e) where
  parts := P.parts.map (mapEmbedding e).toEmbedding
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro B hB C hC hBC
    change B ∈ P.parts.map (mapEmbedding e).toEmbedding at hB
    change C ∈ P.parts.map (mapEmbedding e).toEmbedding at hC
    obtain ⟨B', hB', rfl⟩ := mem_map.mp hB
    obtain ⟨C', hC', rfl⟩ := mem_map.mp hC
    exact (disjoint_map e).mpr (P.disjoint hB' hC' (fun h => hBC (congrArg _ h)))
  sup_parts := by
    rw [sup_map]
    conv_rhs => rw [← P.sup_parts]
    ext x
    simp only [mem_sup, Function.comp_apply, id_eq, mem_map]
    change (∃ i ∈ P.parts, x ∈ i.map e) ↔ ∃ y, (∃ i ∈ P.parts, y ∈ i) ∧ e y = x
    simp only [mem_map]
    exact ⟨fun ⟨B, hB, y, hy, hx⟩ => ⟨y, ⟨B, hB, hy⟩, hx⟩,
      fun ⟨y, ⟨B, hB, hy⟩, hx⟩ => ⟨B, hB, y, hy, hx⟩⟩
  bot_notMem := by
    intro h
    obtain ⟨B, hB, he⟩ := mem_map.mp h
    exact P.ne_empty hB ((map_eq_empty (f := e)).mp he)

private noncomputable def unmapPartition (P : Finpartition (s.map e)) : Finpartition s := by
  let pre (B : Finset κ) := B.preimage e e.injective.injOn
  have undo (B : Finset κ) (hB : B ∈ P.parts) : (pre B).map e = B := by
    ext x
    simp only [mem_map, pre, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp (P.le hB hx)
      exact ⟨y, hx, rfl⟩
  refine Finpartition.ofExistsUnique (P.parts.image pre) ?_ ?_ ?_
  · intro B hB x hx
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
    have hh := P.le hC (mem_preimage.mp hx)
    exact (mem_map' e).mp hh
  · intro x hx
    obtain ⟨B, hB, hxB⟩ := P.exists_mem (mem_map.mpr ⟨x, hx, rfl⟩)
    refine ⟨pre B, ⟨mem_image_of_mem pre hB, mem_preimage.mpr hxB⟩, ?_⟩
    rintro C ⟨hC, hxC⟩
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
    exact congrArg pre (P.eq_of_mem_parts hD hB (mem_preimage.mp hxC) hxB)
  · intro h
    obtain ⟨B, hB, he⟩ := mem_image.mp h
    exact P.ne_empty hB (by rw [← undo _ hB, he, map_empty])

/-- An embedding gives a bijection of partitions of a set and of its image. -/
public noncomputable def finpartitionMapEquiv :
    Finpartition s ≃ Finpartition (s.map e) where
  toFun := mapPartition e
  invFun := unmapPartition e
  left_inv P := Finpartition.ext (by
    change (P.parts.map (mapEmbedding e).toEmbedding).image _ = P.parts
    rw [map_eq_image, image_image]
    exact (image_congr (fun B _ => preimage_map e B)).trans image_id)
  right_inv P := Finpartition.ext (by
    change (P.parts.image _).map (mapEmbedding e).toEmbedding = P.parts
    rw [map_eq_image, image_image]
    refine (image_congr (fun B hB => ?_)).trans image_id
    ext x
    change (x ∈ (B.preimage e e.injective.injOn).map e) ↔ x ∈ B
    simp only [mem_map, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp (P.le hB hx)
      exact ⟨y, hx, rfl⟩)

/-- The transported partition consists of the images of its blocks. -/
public theorem finpartitionMapEquiv_parts (P : Finpartition s) :
    (finpartitionMapEquiv e P).parts = P.parts.map (mapEmbedding e).toEmbedding := by
  unfold finpartitionMapEquiv mapPartition
  rfl

/-- The weighted partition sum is preserved by transport to the image. -/
public theorem partitionSum_map (M : Finset κ → ℝ) :
    (∑ P : Finpartition (s.map e), (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
      ∏ B ∈ P.parts, M B) =
    ∑ P : Finpartition s, (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
      ∏ B ∈ P.parts, M (B.map e) := by
  symm
  apply Fintype.sum_equiv (finpartitionMapEquiv e)
  intro P
  change _ = (-1 : ℝ) ^ (#(P.parts.map (mapEmbedding e).toEmbedding) - 1) *
    (#(P.parts.map (mapEmbedding e).toEmbedding) - 1).factorial *
    ∏ B ∈ P.parts.map (mapEmbedding e).toEmbedding, M B
  rw [card_map, prod_map]
  rfl

end Phi44.Proofs
