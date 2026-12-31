module

public import Mathlib.Order.Partition.Finpartition

/-! Separating partitions of derivative labels for `HistoryJetLocalisation`, P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Finset

variable {ι : Type*} [DecidableEq ι] {A D : Finset ι}

/-- Join two partitions when their underlying sets are disjoint. -/
@[expose] def mergePartitions (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D) :
    Finpartition (A ∪ D) where
  parts := P.parts ∪ Q.parts
  sup_parts := by
    rw [Finset.sup_union, P.sup_parts, Q.sup_parts]
    rfl
  bot_notMem := fun hz => (Finset.mem_union.mp hz).elim P.bot_notMem Q.bot_notMem
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun i hi j hj hij => by
    rcases Finset.mem_union.mp hi with hi | hi <;>
      rcases Finset.mem_union.mp hj with hj | hj
    · exact P.disjoint hi hj hij
    · exact h.mono (P.le hi) (Q.le hj)
    · exact h.symm.mono (Q.le hi) (P.le hj)
    · exact Q.disjoint hi hj hij

theorem mergePartitions_parts_disjoint (h : Disjoint A D) (P : Finpartition A)
    (Q : Finpartition D) : Disjoint P.parts Q.parts := by
  rw [Finset.disjoint_left]
  intro K hP hQ
  exact P.ne_bot hP (disjoint_self.mp <| h.mono (P.le hP) (Q.le hQ))

theorem restrict_merge_left (h : Disjoint A D) (P : Finpartition A)
    (Q : Finpartition D) :
    (mergePartitions h P Q).restrict (Finset.subset_union_left : A ⊆ A ∪ D) = P := by
  apply Finpartition.ext
  ext K
  rw [Finpartition.parts_restrict]
  constructor
  · intro hK
    obtain ⟨hne, hK⟩ := Finset.mem_erase.mp hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    rcases Finset.mem_union.mp hL with hL | hL
    · simpa only [inf_eq_left.mpr (P.le hL)] using hL
    · exact (hne (disjoint_iff.mp (h.symm.mono_left (Q.le hL)))).elim
  · intro hK
    refine Finset.mem_erase.mpr ⟨P.ne_bot hK, Finset.mem_image.mpr ⟨K, ?_, ?_⟩⟩
    · exact Finset.mem_union_left _ hK
    · exact inf_eq_left.mpr (P.le hK)

private theorem merge_comm (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D) :
    (mergePartitions h P Q).parts = (mergePartitions h.symm Q P).parts := Finset.union_comm ..

theorem restrict_merge_right (h : Disjoint A D) (P : Finpartition A)
    (Q : Finpartition D) :
    (mergePartitions h P Q).restrict (Finset.subset_union_right : D ⊆ A ∪ D) = Q := by
  apply Finpartition.ext
  rw [Finpartition.parts_restrict, merge_comm]
  exact congrArg Finpartition.parts (restrict_merge_left h.symm Q P)

theorem merge_restrict (h : Disjoint A D) (T : Finpartition (A ∪ D))
    (hT : ∀ K ∈ T.parts, K ⊆ A ∨ K ⊆ D) :
    mergePartitions h (T.restrict Finset.subset_union_left)
      (T.restrict Finset.subset_union_right) = T := by
  apply Finpartition.ext
  ext K
  change K ∈ (T.restrict Finset.subset_union_left).parts ∪
    (T.restrict Finset.subset_union_right).parts ↔ K ∈ T.parts
  simp only [Finset.mem_union, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro (⟨hn, L, hL, rfl⟩ | ⟨hn, L, hL, rfl⟩)
    · rcases hT L hL with hA | hD
      · simpa only [inf_eq_left.mpr hA] using hL
      · exact (hn (disjoint_iff.mp (h.symm.mono_left hD))).elim
    · rcases hT L hL with hA | hD
      · exact (hn (disjoint_iff.mp (h.mono_left hA))).elim
      · simpa only [inf_eq_left.mpr hD] using hL
  · intro hK
    rcases hT K hK with hA | hD
    · exact Or.inl ⟨T.ne_bot hK, K, hK, inf_eq_left.mpr hA⟩
    · exact Or.inr ⟨T.ne_bot hK, K, hK, inf_eq_left.mpr hD⟩

/-- Partitions with no part crossing the cut are precisely pairs of partitions of the sides. -/
@[expose] def partitionSplit (h : Disjoint A D) :
    Finpartition A × Finpartition D ≃
      {T : Finpartition (A ∪ D) // ∀ K ∈ T.parts, K ⊆ A ∨ K ⊆ D} where
  toFun p := ⟨mergePartitions h p.1 p.2, fun _ hK =>
    (Finset.mem_union.mp hK).imp p.1.le p.2.le⟩
  invFun T := (T.val.restrict Finset.subset_union_left, T.val.restrict Finset.subset_union_right)
  left_inv p := Prod.ext (restrict_merge_left h p.1 p.2) (restrict_merge_right h p.1 p.2)
  right_inv T := Subtype.ext (merge_restrict h T.val T.property)

end SigmaModel.HistoryJetLocalisation

