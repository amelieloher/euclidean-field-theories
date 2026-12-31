module

public import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Insert
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Preimage

/-!
# Moment–cumulant inversion and transport of labels

Partition identities for `LeonovShiryaev` and `JointCumulantDerivative` at L6542–6554.
Adapted from the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/Inversion.lean`
and `lean/Phi44/Proofs/Foundations/Fnd/Cumul/Map.lean`.

-/

public section

open Finset MeasureTheory

namespace SigmaModel.Bg.Cumulants

noncomputable section

section Inversion

variable {ι R : Type*} [DecidableEq ι] [RCLike R]

/-- The cumulant polynomial on a subset of the index set. -/
@[expose] def subsetCumulant (M : Finset ι → R) (s : Finset ι) : R :=
  ∑ P : Finpartition s, (-1 : R) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
    ∏ B ∈ P.parts, M B

private theorem indiscrete_parts (s : Finset ι) (h : s.Nonempty) :
    (⊤ : Finpartition s).parts = {s} := by
  apply Subset.antisymm (Finpartition.parts_top_subset s)
  obtain ⟨B, hB⟩ := (⊤ : Finpartition s).parts_nonempty h.ne_empty
  obtain rfl := mem_singleton.mp (Finpartition.parts_top_subset s hB)
  exact singleton_subset_iff.mpr hB

theorem subsetCumulant_singleton (M : Finset ι → R) (a : ι) :
    subsetCumulant M {a} = M {a} := by
  let _ : Unique (Finpartition ({a} : Finset ι)) :=
    (Finset.isAtom_singleton a).uniqueFinpartition (P := ⊤)
  rw [subsetCumulant, Fintype.sum_unique]
  change ((-1 : R) ^ (#({{a}} : Finset (Finset ι)) - 1) *
    (#({{a}} : Finset (Finset ι)) - 1).factorial *
    ∏ B ∈ ({{a}} : Finset (Finset ι)), M B) = M {a}
  simp

/-- The moment on a finite set is the sum of products of cumulants of the blocks. -/
theorem sum_partition_subsetCumulant (M : Finset ι → R) (s : Finset ι) (hM : M ∅ = 1) :
    (∑ P : Finpartition s, ∏ B ∈ P.parts, subsetCumulant M B) = M s := by
  classical
  induction s using Finset.strongInductionOn generalizing M
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · change (∑ P : Finpartition (⊥ : Finset ι), ∏ B ∈ P.parts, subsetCumulant M B) = M ∅
    rw [hM, Fintype.sum_unique]
    rfl
  let r := s.erase a
  have hrs : r ⊂ s := erase_ssubset ha
  have ha' : a ∉ r := notMem_erase _ _
  have he : insert a r = s := insert_erase ha
  let m (t : R) (B : Finset ι) := M B + t * (M (insert a B) - M {a} * M B)
  have hm (t : R) : m t ∅ = 1 := by simp [m, hM]
  have hI (t : R) := ih r hrs (m t) (hm t)
  have h0 : m 0 = M := funext (fun B => by simp [m])
  have hd (B : Finset ι) :
      HasDerivAt (fun t => m t B) (M (insert a B) - M {a} * M B) 0 := by
    simpa only [m, id_eq, one_mul] using
      (((hasDerivAt_id (0 : R)).mul_const (M (insert a B) - M {a} * M B)).const_add (M B))
  have hk (P : Finpartition r) (B : Finset ι) (hB : B ∈ P.parts) :
      HasDerivAt (fun t => subsetCumulant (m t) B) (subsetCumulant M (insert a B)) 0 :=
    hasDerivAt_partitionSum
      (fun h => ha' (P.le hB h)) (P.nonempty_of_mem_parts hB)
      (fun C _ => congrFun h0 C) (fun C _ => hd C)
  have hsum : HasDerivAt (fun t => ∑ P : Finpartition r, ∏ B ∈ P.parts, subsetCumulant (m t) B)
      (∑ P : Finpartition r, ∑ B ∈ P.parts, subsetCumulant M (insert a B) *
        ∏ C ∈ P.parts.erase B, subsetCumulant M C) 0 := by
    apply HasDerivAt.fun_sum
    intro P _
    have h := HasDerivAt.fun_finsetProd (fun B hB => hk P B hB)
    simpa only [h0, smul_eq_mul, mul_comm] using h
  have hf := funext hI
  rw [hf] at hsum
  have hsum_eq := hsum.unique (hd r)
  calc
    _ = ∑ P : Finpartition (insert a r), ∏ B ∈ P.parts, subsetCumulant M B := by rw [he]
    _ = M s := by
      rw [partitionProducts_insert ha', subsetCumulant_singleton, hsum_eq, he]
      have h := hI 0
      rw [h0] at h
      rw [h]
      ring

/-- Uniqueness of the cumulants determined by the moment partition formula. -/
theorem subsetCumulant_unique (M K : Finset ι → R) (s : Finset ι) (hs : s.Nonempty)
    (hM : M ∅ = 1) (hK : ∀ B ⊆ s, (∑ P : Finpartition B, ∏ C ∈ P.parts, K C) = M B) :
    subsetCumulant M s = K s := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  have ht := indiscrete_parts s hs
  have hp (P : Finpartition s) (hP : P ≠ ⊤) :
      (∏ B ∈ P.parts, subsetCumulant M B) = ∏ B ∈ P.parts, K B := by
    apply prod_congr rfl
    intro B hB
    have hss : B ⊂ s := by
      refine ssubset_of_subset_of_ne (P.le hB) ?_
      rintro rfl
      apply hP
      apply Finpartition.ext
      rw [ht]
      ext C
      simp only [mem_singleton]
      exact ⟨fun hC => le_antisymm (P.le hC) (by
        have hCB : C = B := by
          obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
          exact P.eq_of_mem_parts hC hB hx (P.le hC hx)
        exact hCB.ge), fun h => h ▸ hB⟩
    exact ih B hss (P.nonempty_of_mem_parts hB) fun C hC => hK C (hC.trans (P.le hB))
  have he := (sum_partition_subsetCumulant M s hM).trans (hK s Subset.rfl).symm
  rw [← Finset.sum_erase_add _ _ (mem_univ (⊤ : Finpartition s)),
    ← Finset.sum_erase_add _ _ (mem_univ (⊤ : Finpartition s)), ht,
    prod_singleton, prod_singleton] at he
  have hsums : (∑ P ∈ (univ : Finset (Finpartition s)).erase ⊤,
      ∏ B ∈ P.parts, subsetCumulant M B) =
      ∑ P ∈ (univ : Finset (Finpartition s)).erase ⊤, ∏ B ∈ P.parts, K B :=
    sum_congr rfl fun P hP => hp P (ne_of_mem_erase hP)
  rw [hsums] at he
  exact add_left_cancel he

end Inversion

section Transport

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
noncomputable def finpartitionMapEquiv :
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

/-- The weighted partition sum is preserved by transport to the image. -/
theorem partitionSum_map {R : Type*} [RCLike R] (M : Finset κ → R) :
    (∑ P : Finpartition (s.map e), (-1 : R) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
      ∏ B ∈ P.parts, M B) =
    ∑ P : Finpartition s, (-1 : R) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
      ∏ B ∈ P.parts, M (B.map e) := by
  symm
  apply Fintype.sum_equiv (finpartitionMapEquiv e)
  intro P
  change _ = (-1 : R) ^ (#(P.parts.map (mapEmbedding e).toEmbedding) - 1) *
    (#(P.parts.map (mapEmbedding e).toEmbedding) - 1).factorial *
    ∏ B ∈ P.parts.map (mapEmbedding e).toEmbedding, M B
  rw [card_map, prod_map]
  rfl
end Transport

theorem subsetCumulant_map {I J R : Type*} [DecidableEq I] [DecidableEq J] [RCLike R]
    (e : I ↪ J) (M : Finset J → R) (s : Finset I) :
    subsetCumulant M (s.map e) = subsetCumulant (fun b => M (b.map e)) s :=
  partitionSum_map e M

theorem subsetCumulant_eq_jointCumulant {Ω I R : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [RCLike R] (μ : Measure Ω) (X : I → Ω → R) (s : Finset I) :
    subsetCumulant (fun b => ∫ x, ∏ i ∈ b, X i x ∂μ) s =
      jointCumulant μ (fun i : s => X i.val) := by
  let e : s ↪ I := Function.Embedding.subtype _
  have he : (univ : Finset s).map e = s := by
    change (univ : Finset s).map (Function.Embedding.subtype (· ∈ s)) = s
    rw [univ_eq_attach, attach_map_val]
  nth_rw 1 [← he]
  rw [subsetCumulant_map]
  simp only [jointCumulant, subsetCumulant, prod_map, e, Function.Embedding.subtype_apply]

end

end SigmaModel.Bg.Cumulants
