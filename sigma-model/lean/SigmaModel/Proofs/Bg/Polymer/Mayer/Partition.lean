module

public import SigmaModel.Proofs.Bg.Polymer.Mayer.Relabel

/-!
# Splitting off the block containing a distinguished position

This is the rooted form of the connected-component grouping in L1712 and L2906–L2909.
-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg.Mayer

open Polymer Finset

universe u

variable {V : Type u} [Fintype V]

private noncomputable def partitionsOn (S : Finset V) : Finset (Finset (Finset V)) :=
  univ.filter (fun π =>
    (∀ D ∈ π, D.Nonempty) ∧ pairwiseDisjoint id π ∧ π.biUnion id = S)

private theorem mem_partitionsOn {S : Finset V} {π : Finset (Finset V)} :
    π ∈ partitionsOn S ↔
      (∀ D ∈ π, D.Nonempty) ∧ pairwiseDisjoint id π ∧ π.biUnion id = S := by
  simp [partitionsOn]

private theorem part_le {S : Finset V} {π : Finset (Finset V)} {D : Finset V}
    (hπ : π ∈ partitionsOn S) (hD : D ∈ π) : D ⊆ S := by
  intro a ha
  rw [← (mem_partitionsOn.mp hπ).2.2]
  exact mem_biUnion.mpr ⟨D, hD, ha⟩

private theorem part_unique {S : Finset V} {π : Finset (Finset V)} {U D : Finset V} {a : V}
    (hπ : π ∈ partitionsOn S) (hU : U ∈ π) (hD : D ∈ π) (haU : a ∈ U) (haD : a ∈ D) :
    U = D := by
  by_contra hne
  exact Finset.disjoint_left.mp ((mem_partitionsOn.mp hπ).2.1 U hU D hD hne) haU haD

private theorem erase_partition {S : Finset V} {π : Finset (Finset V)} {D : Finset V}
    (hπ : π ∈ partitionsOn S) (hD : D ∈ π) :
    π.erase D ∈ partitionsOn (S \ D) := by
  obtain ⟨hne, hdis, hcov⟩ := mem_partitionsOn.mp hπ
  refine mem_partitionsOn.mpr ⟨fun U hU => hne U (mem_of_mem_erase hU),
    fun U hU W hW hn => hdis U (mem_of_mem_erase hU) W (mem_of_mem_erase hW) hn, ?_⟩
  ext a
  simp only [mem_biUnion, id_eq, mem_sdiff, mem_erase]
  constructor
  · rintro ⟨U, ⟨hUD, hU⟩, ha⟩
    exact ⟨part_le hπ hU ha, fun hd => hUD (part_unique hπ hU hD ha hd)⟩
  · intro ⟨ha, hn⟩
    rw [← hcov] at ha
    obtain ⟨U, hU, haU⟩ := mem_biUnion.mp ha
    exact ⟨U, ⟨fun h => hn (h ▸ haU), hU⟩, haU⟩

private theorem insert_partition {S : Finset V} {π : Finset (Finset V)} {D : Finset V}
    (hπ : π ∈ partitionsOn (S \ D)) (hD : D ⊆ S) (hne : D.Nonempty) :
    insert D π ∈ partitionsOn S := by
  obtain ⟨hne', hdis, hcov⟩ := mem_partitionsOn.mp hπ
  have hdisD : ∀ U ∈ π, Disjoint D U := by
    intro U hU
    exact Finset.disjoint_left.mpr (fun a ha hb => (mem_sdiff.mp (part_le hπ hU hb)).2 ha)
  refine mem_partitionsOn.mpr ⟨?_, ?_, ?_⟩
  · intro U hU
    rcases mem_insert.mp hU with rfl | h
    · exact hne
    · exact hne' U h
  · intro U hU W hW hUW
    rcases mem_insert.mp hU with rfl | hU'
    · exact hdisD W ((mem_insert.mp hW).resolve_left hUW.symm)
    · rcases mem_insert.mp hW with rfl | hW'
      · exact (hdisD U hU').symm
      · exact hdis U hU' W hW' hUW
  · rw [biUnion_insert, hcov]
    exact union_sdiff_of_subset hD

private theorem sum_partitions_root {S : Finset V} {r : V} (hr : r ∈ S)
    (w : Finset V → ℂ) :
    (∑ π ∈ partitionsOn S, ∏ D ∈ π, w D) =
      ∑ D ∈ S.powerset.filter (fun D => r ∈ D),
        w D * ∑ π ∈ partitionsOn (S \ D), ∏ U ∈ π, w U := by
  have hroot (π : Finset (Finset V)) (hπ : π ∈ partitionsOn S) :
      ∃ D ∈ π, r ∈ D := by
    have : r ∈ π.biUnion id := (mem_partitionsOn.mp hπ).2.2 ▸ hr
    simpa only [mem_biUnion, id_eq] using this
  calc
    _ = ∑ π ∈ partitionsOn S, ∑ D ∈ π.filter (fun D => r ∈ D), ∏ U ∈ π, w U := by
      refine sum_congr rfl (fun π hπ => ?_)
      obtain ⟨D, hD, hrD⟩ := hroot π hπ
      have hf : π.filter (fun D => r ∈ D) = {D} := by
        ext U
        rw [mem_filter, mem_singleton]
        exact ⟨fun h => part_unique hπ h.1 hD h.2 hrD, fun h => h ▸ ⟨hD, hrD⟩⟩
      rw [hf, sum_singleton]
    _ = ∑ D ∈ S.powerset.filter (fun D => r ∈ D),
          ∑ π ∈ (partitionsOn S).filter (fun π => D ∈ π), ∏ U ∈ π, w U := by
      apply sum_comm'
      intro π D
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hp, hd, hrd⟩
        exact ⟨⟨hp, hd⟩, part_le hp hd, hrd⟩
      · rintro ⟨⟨hp, hd⟩, _, hrd⟩
        exact ⟨hp, hd, hrd⟩
    _ = _ := by
      refine sum_congr rfl (fun D hD => ?_)
      obtain ⟨hsub, hrd⟩ := mem_filter.mp hD
      rw [mul_sum]
      have hn (π : Finset (Finset V)) (hπ : π ∈ partitionsOn (S \ D)) : D ∉ π :=
        fun h => (mem_sdiff.mp (part_le hπ h hrd)).2 hrd
      refine sum_nbij' (fun π => π.erase D) (insert D) ?_ ?_ ?_ ?_ ?_
      · intro π hπ
        exact erase_partition (mem_filter.mp hπ).1 (mem_filter.mp hπ).2
      · intro π hπ
        exact mem_filter.mpr ⟨insert_partition hπ (mem_powerset.mp hsub) ⟨r, hrd⟩,
          mem_insert_self _ _⟩
      · exact fun _ hπ => insert_erase (mem_filter.mp hπ).2
      · exact fun π hπ => erase_insert (hn π hπ)
      · exact fun _ hπ => (mul_prod_erase _ _ (mem_filter.mp hπ).2).symm

omit [Fintype V] in
private theorem biUnion_map_blocks {W : Type*} (f : W ↪ V) (π : Finset (Finset W)) :
    (π.map (mapEmbedding f).toEmbedding).biUnion id = (π.biUnion id).map f := by
  ext a
  simp only [mem_biUnion, mem_map, id_eq]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, ha⟩
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    exact ⟨b, ⟨U, hU, hb⟩, rfl⟩
  · rintro ⟨b, ⟨U, hU, hb⟩, rfl⟩
    exact ⟨U.map f, ⟨U, hU, rfl⟩, mem_map_of_mem f hb⟩

private theorem map_partitionsOn {W : Type*} [Fintype W] (f : W ↪ V)
    (π : Finset (Finset W)) (S : Finset W) :
    π.map (mapEmbedding f).toEmbedding ∈ partitionsOn (S.map f) ↔ π ∈ partitionsOn S := by
  simp only [mem_partitionsOn, biUnion_map_blocks, (map_injective f).eq_iff]
  constructor
  · intro ⟨hn, hd, hu⟩
    refine ⟨fun D hD => map_nonempty.mp (hn _ (mem_map_of_mem _ hD)), ?_, hu⟩
    intro D hD U hU hne
    exact (disjoint_map f).mp
      (hd _ (mem_map_of_mem _ hD) _ (mem_map_of_mem _ hU) (fun he => hne (map_injective f he)))
  · intro ⟨hn, hd, hu⟩
    refine ⟨?_, ?_, hu⟩
    · rintro _ h
      obtain ⟨D, hD', rfl⟩ := mem_map.mp h
      exact (hn D hD').map
    · intro D hD U hU hne
      obtain ⟨D, hD', rfl⟩ := mem_map.mp hD
      obtain ⟨U, hU', rfl⟩ := mem_map.mp hU
      exact (disjoint_map f).mpr (hd _ hD' _ hU' (fun h => hne (congrArg (map f) h)))

private theorem exists_partition_subtype (S : Finset V) (π : Finset (Finset V))
    (hπ : π ∈ partitionsOn S) :
    ∃ q : Finset (Finset S),
      q.map (mapEmbedding (Function.Embedding.subtype (· ∈ S))).toEmbedding = π := by
  let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
  refine ⟨π.image (Finset.subtype (· ∈ S)), ?_⟩
  have hmap (D : Finset V) (hD : D ∈ π) : (D.subtype (· ∈ S)).map f = D := by
    rw [show f = Function.Embedding.subtype (· ∈ S) by rfl, subtype_map,
      filter_eq_self.mpr (fun x hx => part_le hπ hD hx)]
  ext D
  simp only [mem_map, mem_image]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    change (U.subtype (· ∈ S)).map f ∈ π
    rwa [hmap U hU]
  · intro hD
    exact ⟨D.subtype (· ∈ S), ⟨D, hD, rfl⟩, hmap D hD⟩

private noncomputable def induceBlockIso (G : SimpleGraph V) (S : Finset V) (D : Finset S) :
    ((G.induce (S : Set V)).induce (D : Set S)) ≃g
      G.induce ((D.map (Function.Embedding.subtype (· ∈ S))) : Set V) := by
  let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let e : D ≃ ↥(D.map f) := Equiv.ofBijective
    (fun x => ⟨f x, mem_map_of_mem _ x.property⟩) (by
      constructor
      · intro x y h
        exact Subtype.ext (f.injective (congrArg (fun y : ↥(D.map f) => (y : V)) h))
      · intro y
        obtain ⟨x, hx, hxy⟩ := mem_map.mp y.property
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
  exact { toEquiv := e, map_rel_iff' := Iff.rfl }

private theorem hardCore_partition_sum (expand : UrsellGraphExpansion.Stmt.{u})
    (G : SimpleGraph V) :
    hardCore G = ∑ π ∈ partitionsOn (univ : Finset V),
      ∏ D ∈ π, (ursell (G.induce (D : Set V)) : ℂ) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) (expand G)
  simpa only [hardCore, partitionsOn, Int.cast_ite, Int.cast_zero, Int.cast_one,
    Int.cast_sum, Int.cast_prod] using h

private theorem hardCore_induce_as_partition_sum (expand : UrsellGraphExpansion.Stmt.{u})
    (G : SimpleGraph V) (S : Finset V) :
    hardCore (G.induce (S : Set V)) =
      ∑ π ∈ partitionsOn S, ∏ D ∈ π, (ursell (G.induce (D : Set V)) : ℂ) := by
  let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have huniv : (univ : Finset S).map f = S := by
    ext a
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨x, h⟩ => h ▸ x.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  rw [hardCore_partition_sum expand]
  refine sum_bij (fun π _ => π.map (mapEmbedding f).toEmbedding) ?_ ?_ ?_ ?_
  · intro π hπ
    have hh := (map_partitionsOn f π univ).mpr hπ
    simpa only [huniv] using hh
  · intro π _ q _ hq
    exact map_injective _ hq
  · intro π hπ
    obtain ⟨q, hq⟩ := exists_partition_subtype S π hπ
    exact ⟨q, (map_partitionsOn f q univ).mp (by rw [huniv, hq]; exact hπ), hq⟩
  · intro π _
    rw [prod_map]
    refine prod_congr rfl (fun D _ => ?_)
    exact congrArg (fun z : ℤ => (z : ℂ)) (ursell_iso (induceBlockIso G S D))

/-- Distinguishing one position gives the block containing it and a residual graph. -/
theorem hardCore_root (expand : UrsellGraphExpansion.Stmt.{u}) (G : SimpleGraph V)
    (r : V) :
    hardCore G =
      ∑ D ∈ (univ : Finset V).powerset.filter (fun D => r ∈ D),
        (ursell (G.induce (D : Set V)) : ℂ) * hardCore (G.induce ((Dᶜ : Finset V) : Set V)) := by
  rw [hardCore_partition_sum expand, sum_partitions_root (mem_univ r)]
  simp only [← hardCore_induce_as_partition_sum expand, ← compl_eq_univ_sdiff]

end SigmaModel.Bg.Mayer
