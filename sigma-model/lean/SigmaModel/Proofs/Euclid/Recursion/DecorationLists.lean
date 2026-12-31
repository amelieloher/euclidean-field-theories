module

public import SigmaModel.Proofs.Euclid.Recursion.Decorations
public import Mathlib.Data.Finset.Dedup

/-!
# Permutations of the incident coordinate lists
P2:L2625–2633. These identities retain occurrence labels even when
several labels refer to the same parameter coordinate.
-/

public section

open Finset

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {n : ℕ} {L I κ : Type} [DecidableEq L]
variable (e : Fin n ↪ L) (c : OrderedFinpartition n)
variable (w : Fin c.length → Option I) (label : L → κ)

@[expose] def firstLabel (i : Fin c.length) : L :=
  e (c.emb i ⟨0,c.partSize_pos i⟩)

omit [DecidableEq L] in
theorem mappedBlock_single (i : Fin c.length) (hi : c.partSize i = 1) :
    mappedBlock e c i = {firstLabel e c i} := by
  ext j
  simp only [mappedBlock, mem_map, mem_orderedBlock, Set.mem_range, mem_singleton]
  constructor
  · rintro ⟨k,⟨r,rfl⟩,rfl⟩
    congr 2
    apply Fin.ext
    have := r.isLt
    omega
  · intro hj
    exact ⟨c.emb i ⟨0,c.partSize_pos i⟩,⟨_,rfl⟩,hj.symm⟩

omit [DecidableEq L] in
theorem firstLabel_injective : Function.Injective (firstLabel e c) := by
  intro i j h
  by_contra hne
  exact c.emb_ne_emb_of_ne hne (e.injective h)

theorem directSet_image (hv : ∀ i, w i = none → c.partSize i = 1) :
    directSet e c w = (directIndices c w).image (firstLabel e c) := by
  ext j
  simp only [directSet, mem_biUnion, mem_image]
  constructor <;> rintro ⟨i,hi,hj⟩
  · rw [mappedBlock_single e c i (hv i (mem_filter.mp hi).2)] at hj
    exact ⟨i,hi,(mem_singleton.mp hj).symm⟩
  · exact ⟨i,hi,by simp [mappedBlock_single e c i (hv i (mem_filter.mp hi).2),hj]⟩

/-- The increasing enumeration of one block and its unordered list
have the same occurrence multiset. -/
theorem block_list_perm (i : Fin c.length) :
    (List.ofFn (fun j => e (c.emb i j))).Perm (mappedBlock e c i).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact List.nodup_ofFn.mpr (e.injective.comp (c.emb_strictMono i).injective)
  · exact nodup_toList _
  · ext j
    simp [List.mem_ofFn, mappedBlock, mem_orderedBlock, Set.mem_range]

private theorem index_list_perm :
    (List.ofFn (fun i : Fin c.length => i)).Perm
      ((directIndices c w).toList ++ (movingIndices c w).toList) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact List.nodup_ofFn.mpr Function.injective_id
  · rw [List.nodup_append]
    refine ⟨nodup_toList _,nodup_toList _,?_⟩
    intro i hi j hj he
    subst j
    exact (mem_filter.mp (mem_toList.mp hj)).2 (mem_filter.mp (mem_toList.mp hi)).2
  · ext i
    simp [List.mem_ofFn, directIndices, movingIndices, em]

@[expose] def incidentWord (i : Fin c.length) : κ ⊕ I :=
  (w i).elim (.inl (label (firstLabel e c i))) Sum.inr

private theorem direct_list_perm (hv : ∀ i, w i = none → c.partSize i = 1) :
    ((directIndices c w).toList.map (incidentWord e c w label)).Perm
      (((directSet e c w).toList.map label).map Sum.inl) := by
  have he : (directIndices c w).toList.map (incidentWord e c w label) =
      (directIndices c w).toList.map (fun i => Sum.inl (label (firstLabel e c i))) := by
    apply List.map_congr_left
    intro i hi
    simp [incidentWord,(mem_filter.mp (mem_toList.mp hi)).2]
  rw [he, directSet_image e c w hv, List.map_map]
  have h : ((directIndices c w).toList.map (firstLabel e c)).Perm
      ((directIndices c w).image (firstLabel e c)).toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (nodup_toList _).map (firstLabel_injective e c)
    · exact nodup_toList _
    · ext j
      simp
  simpa only [List.map_map, Function.comp_def] using h.map (fun j => (Sum.inl (label j) : κ ⊕ I))

private theorem moving_list_perm :
    ((movingIndices c w).toList.map (incidentWord e c w label)).Perm
      ((movingPartition e c w).parts.attach.toList.map
        (fun B => Sum.inr (movingComponent e c w B))) := by
  have ha : ((movingIndices c w).attach.toList.map Subtype.val).Perm
      (movingIndices c w).toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (nodup_toList _).map Subtype.val_injective
    · exact nodup_toList _
    · ext i
      simp
  have hb : ((movingIndices c w).attach.toList.map (movingEquiv e c w)).Perm
      (movingPartition e c w).parts.attach.toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (nodup_toList _).map (movingEquiv e c w).injective
    · exact nodup_toList _
    · ext B
      simp only [List.mem_toFinset, List.mem_map, mem_toList, mem_attach, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨(movingEquiv e c w).symm B, Equiv.apply_symm_apply _ _⟩⟩
  refine (ha.map (incidentWord e c w label)).symm.trans ?_
  refine List.Perm.trans ?_ (hb.map (fun B => (Sum.inr (movingComponent e c w B) : κ ⊕ I)))
  simp only [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def, incidentWord, movingComponent_eq e c w i, Option.elim_some]

theorem incident_word_perm (hv : ∀ i, w i = none → c.partSize i = 1) :
    (List.ofFn (incidentWord e c w label)).Perm
      (((directSet e c w).toList.map label).map Sum.inl ++
        (movingPartition e c w).parts.attach.toList.map
          (fun B => Sum.inr (movingComponent e c w B))) := by
  have h := (index_list_perm c w).map (incidentWord e c w label)
  simp only [List.map_ofFn, Function.comp_def, List.map_append] at h
  exact h.trans ((direct_list_perm e c w label hv).append (moving_list_perm e c w label))

end

end SigmaModel.EuclidRecursion
