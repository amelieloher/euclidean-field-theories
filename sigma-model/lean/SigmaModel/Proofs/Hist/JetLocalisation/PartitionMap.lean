module

public import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Preimage

/-! Reindexing the partitions of a subset of labels, P2:L2220–2226 and P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

private theorem sup_parts_of_mem {F : Finset (Finset ι)} {A : Finset ι}
    (hmem : ∀ x, (∃ K ∈ F, x ∈ K) ↔ x ∈ A) : F.sup id = A := by
  ext x
  rw [Finset.mem_sup]
  exact hmem x

@[expose] def mapPartition (e : ι ↪ κ) {A : Finset ι} (P : Finpartition A) :
    Finpartition (A.map e) where
  parts := P.parts.image (Finset.map e)
  sup_parts := by
    apply sup_parts_of_mem
    intro x
    constructor
    · rintro ⟨K, hK, hx⟩
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨y, P.le hL hy, rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨K, hK, hyK⟩ := P.exists_mem hy
      exact ⟨K.map e, Finset.mem_image_of_mem _ hK, Finset.mem_map.mpr ⟨y, hyK, rfl⟩⟩
  bot_notMem := by
    intro h
    obtain ⟨K, hK, he⟩ := Finset.mem_image.mp h
    exact P.ne_empty hK (Finset.map_eq_empty.mp he)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun K hK L hL hne => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hL
    have hab := P.disjoint ha hb (fun h => hne (h ▸ rfl))
    simp only [Function.id_def, Finset.disjoint_left] at hab ⊢
    rintro x hx hy
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b', hb', he⟩ := Finset.mem_map.mp hy
    obtain rfl := e.injective he
    exact hab ha' hb'

omit [DecidableEq ι] [DecidableEq κ] in
private theorem map_preimage_of_subset {e : ι ↪ κ} {A : Finset ι} {K : Finset κ}
    (hK : K ⊆ A.map e) : (K.preimage e e.injective.injOn).map e = K := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_preimage.mp hy
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (hK hx)
    exact Finset.mem_map.mpr ⟨y, Finset.mem_preimage.mpr hx, rfl⟩

@[expose] noncomputable def unmapPartition (e : ι ↪ κ) {A : Finset ι}
    (P : Finpartition (A.map e)) : Finpartition A where
  parts := P.parts.image fun K => K.preimage e e.injective.injOn
  sup_parts := by
    apply sup_parts_of_mem
    intro x
    constructor
    · rintro ⟨K, hK, hx⟩
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
      have he := P.le hL (Finset.mem_preimage.mp hx)
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp he
      exact e.injective hyx ▸ hy
    · intro hx
      obtain ⟨K, hK, hxK⟩ := P.exists_mem (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      exact ⟨_, Finset.mem_image_of_mem _ hK, Finset.mem_preimage.mpr hxK⟩
  bot_notMem := by
    intro h
    obtain ⟨K, hK, he⟩ := Finset.mem_image.mp h
    exact P.ne_empty hK (by rw [← map_preimage_of_subset (P.le hK), he]; rfl)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun K hK L hL hne => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hL
    have hab := P.disjoint ha hb (fun h => hne (h ▸ rfl))
    simp only [Function.id_def, Finset.disjoint_left] at hab ⊢
    exact fun x hx hy => hab (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy)

theorem unmap_map_partition (e : ι ↪ κ) {A : Finset ι} (P : Finpartition A) :
    unmapPartition e (mapPartition e P) = P := by
  apply Finpartition.ext
  simp [unmapPartition, mapPartition, Finset.image_image, Function.comp_def]

theorem map_unmap_partition (e : ι ↪ κ) {A : Finset ι} (P : Finpartition (A.map e)) :
    mapPartition e (unmapPartition e P) = P := by
  apply Finpartition.ext
  change (P.parts.image fun K => K.preimage e e.injective.injOn).image (Finset.map e) = _
  rw [Finset.image_image]
  exact (Finset.image_congr (fun K hK => map_preimage_of_subset (P.le hK))).trans Finset.image_id'

/-- Partitions are invariant under reindexing by an embedding onto the chosen label set. -/
@[expose] noncomputable def partitionMapEquiv (e : ι ↪ κ) (A : Finset ι) :
    Finpartition A ≃ Finpartition (A.map e) :=
  ⟨mapPartition e, unmapPartition e, unmap_map_partition e, map_unmap_partition e⟩

end SigmaModel.HistoryJetLocalisation
