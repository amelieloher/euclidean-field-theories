module

public import Mathlib.Order.Partition.Finpartition
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Insert

/-!
# Arbitrary partition sums under insertion, P2:L2610–2614.
The insertion equivalence is from this repository,
`SigmaModel/Proofs/Bg/Gauss2/Cumulants/Insert.lean`, adapted there from
the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/Insert.lean`.

-/

public section

open Finset

namespace SigmaModel.EuclidCumulants

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι}

private theorem not_mem_part (ha : a ∉ s) (P : Finpartition s) {B : Finset ι}
    (hB : B ∈ P.parts) : a ∉ B := fun h => ha (P.le hB h)

private def insertPart (ha : a ∉ s) (P : Finpartition s) (B : P.parts) :
    Finpartition (insert a s) where
  parts := insert (insert a B.val) (P.parts.erase B.val)
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro C hC D hD hCD
    rcases mem_insert.mp hC with rfl | hC <;> rcases mem_insert.mp hD with rfl | hD
    · exact (hCD rfl).elim
    · exact disjoint_insert_left.mpr ⟨not_mem_part ha P (mem_of_mem_erase hD),
        P.disjoint B.property (mem_of_mem_erase hD) (ne_of_mem_erase hD).symm⟩
    · exact (disjoint_insert_left.mpr ⟨not_mem_part ha P (mem_of_mem_erase hC),
        P.disjoint B.property (mem_of_mem_erase hC) (ne_of_mem_erase hC).symm⟩).symm
    · exact P.disjoint (mem_of_mem_erase hC) (mem_of_mem_erase hD) hCD
  sup_parts := by
    have hs := P.sup_parts
    rw [← insert_erase B.property, sup_insert, id_eq] at hs
    rw [sup_insert, id_eq]
    exact (insert_union _ _ _).trans (congrArg (insert a) hs)
  bot_notMem := by
    simp only [mem_insert, mem_erase, not_or]
    exact ⟨Ne.symm (insert_ne_empty _ _), fun h => P.bot_notMem h.2⟩

private def insertSingleton (ha : a ∉ s) (P : Finpartition s) : Finpartition (insert a s) :=
  P.extend (singleton_ne_empty a) (by simpa [disjoint_singleton_right]) (by simp)

private theorem restrictionParts (ha : a ∉ s) (P : Finpartition (insert a s)) :
    let B := P.part a
    (P.restrict (subset_insert a s)).parts =
      (insert (B.erase a) (P.parts.erase B)).erase ∅ := by
  dsimp only
  rw [Finpartition.parts_restrict]
  have hB := P.part_mem.2 (mem_insert_self a s)
  conv_lhs => rw [← insert_erase hB, image_insert]
  congr 1
  have he (Q : Finset ι) (hQ : Q ∈ P.parts) : Q ⊓ s = Q.erase a := by
    ext x
    change x ∈ Q ∩ s ↔ x ∈ Q.erase a
    rw [mem_inter, mem_erase]
    constructor
    · exact fun h => ⟨fun hxa => ha (hxa ▸ h.2), h.1⟩
    · intro h
      exact ⟨h.2, (mem_insert.mp (P.le hQ h.2)).resolve_left h.1⟩
  rw [he _ hB]
  congr 1
  exact image_congr (fun Q hQ => by
    have hn : a ∉ Q := fun hm =>
      (ne_of_mem_erase hQ) (P.part_eq_of_mem (mem_of_mem_erase hQ) hm).symm
    rw [he _ (mem_of_mem_erase hQ), erase_eq_of_notMem hn, id_eq])
    |>.trans image_id

private def mark (ha : a ∉ s) (P : Finpartition (insert a s)) :
    Σ Q : Finpartition s, Option Q.parts :=
  let Q := P.restrict (subset_insert a s)
  let B := P.part a
  ⟨Q, if h : B.erase a = ∅ then none else
    some ⟨B.erase a, by rw [restrictionParts ha]; exact mem_erase.mpr ⟨h, mem_insert_self _ _⟩⟩⟩

private def unmark (ha : a ∉ s) (p : Σ Q : Finpartition s, Option Q.parts) :
    Finpartition (insert a s) :=
  match p with
  | ⟨Q, none⟩ => insertSingleton ha Q
  | ⟨Q, some B⟩ => insertPart ha Q B

private theorem unmark_mark (ha : a ∉ s) (P : Finpartition (insert a s)) :
    unmark ha (mark ha P) = P := by
  let B := P.part a
  have hB : B ∈ P.parts := P.part_mem.2 (mem_insert_self a s)
  have haB : a ∈ B := P.mem_part (mem_insert_self a s)
  have hR := restrictionParts ha P
  change _ = (insert (B.erase a) (P.parts.erase B)).erase ∅ at hR
  have hrest : ∅ ∉ P.parts.erase B := fun h => P.bot_notMem (mem_of_mem_erase h)
  by_cases he : B.erase a = ∅
  · have hb : B = {a} := by rw [← insert_erase haB, he]; rfl
    apply Finpartition.ext
    have hm : (mark ha P).2 = none := dite_eq_left he
    change (unmark ha ⟨_, (mark ha P).2⟩).parts = _
    rw [hm]
    change insert {a} (P.restrict (subset_insert a s)).parts = _
    rw [hR, he, erase_insert hrest, ← hb, insert_erase hB]
  · have hm : (mark ha P).2 = some ⟨B.erase a, by
      change B.erase a ∈ (P.restrict (subset_insert a s)).parts
      rw [hR]
      exact mem_erase.mpr ⟨he, mem_insert_self _ _⟩⟩ := dite_eq_right he
    apply Finpartition.ext
    change (unmark ha ⟨_, (mark ha P).2⟩).parts = _
    rw [hm]
    change insert (insert a (B.erase a))
      ((P.restrict (subset_insert a s)).parts.erase (B.erase a)) = _
    have hne : B.erase a ∉ P.parts.erase B := by
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr he
      intro h
      exact (ne_of_mem_erase h) (P.eq_of_mem_parts (mem_of_mem_erase h) hB hx (mem_of_mem_erase hx))
    rw [hR, erase_insert_of_ne he, erase_eq_of_notMem hrest,
      erase_insert hne, insert_erase haB, insert_erase hB]

private theorem mark_unmark (ha : a ∉ s) (p : Σ Q : Finpartition s, Option Q.parts) :
    mark ha (unmark ha p) = p := by
  obtain ⟨P, B | B⟩ := p
  · let Q := insertSingleton ha P
    have hpa : Q.part a = {a} := Q.part_eq_of_mem (mem_insert_self _ _) (mem_singleton_self _)
    have hparts : (Q.restrict (subset_insert a s)).parts = P.parts := by
      rw [restrictionParts ha, hpa]
      change (insert (({a} : Finset ι).erase a) ((insert {a} P.parts).erase {a})).erase ∅ = _
      rw [erase_singleton, erase_insert (fun h => not_mem_part ha P h (mem_singleton_self _)),
        erase_insert P.empty_notMem_parts]
    have hQ := Finpartition.ext hparts
    apply Sigma.ext hQ
    change HEq (if _ : (Q.part a).erase a = ∅ then none else some _) none
    rw [dite_eq_left (by rw [hpa, erase_singleton])]
    have hnone (T T' : Finpartition s) (h : T = T') :
        HEq (none : Option T.parts) (none : Option T'.parts) := by
      cases h
      rfl
    exact hnone _ _ hQ
  · let Q := insertPart ha P B
    have hpa : Q.part a = insert a B.val :=
      Q.part_eq_of_mem (mem_insert_self _ _) (mem_insert_self _ _)
    have he : (Q.part a).erase a = B.val := by
      rw [hpa, erase_insert (not_mem_part ha P B.property)]
    have hi : insert a B.val ∉ P.parts.erase B.val :=
      fun h => not_mem_part ha P (mem_of_mem_erase h) (mem_insert_self _ _)
    have hparts : (Q.restrict (subset_insert a s)).parts = P.parts := by
      rw [restrictionParts ha, he, hpa]
      change (insert B.val ((insert (insert a B.val) (P.parts.erase B.val)).erase
        (insert a B.val))).erase ∅ = _
      rw [erase_insert hi, insert_erase B.property, erase_eq_of_notMem P.empty_notMem_parts]
    have hQ := Finpartition.ext hparts
    apply Sigma.ext hQ
    change HEq (if _ : (Q.part a).erase a = ∅ then none else some _) (some B)
    rw [dite_eq_right (he.trans_ne (P.ne_empty B.property))]
    have hval : ∀ (T T' : Finpartition s) (E : T.parts) (E' : T'.parts),
        T = T' → E.val = E'.val → HEq (some E) (some E') := by
      intro T T' E E' hT hE
      cases hT
      cases Subtype.ext hE
      rfl
    exact hval _ _ _ _ hQ he

/-- Adjoining an index either adds a singleton or inserts it into one existing block. -/
private def finpartitionInsertEquiv (ha : a ∉ s) :
    Finpartition (insert a s) ≃ Σ P : Finpartition s, Option P.parts :=
  ⟨mark ha, unmark ha, unmark_mark ha, mark_unmark ha⟩

/-- Summing any function of the blocks after adjoining one fresh occurrence. -/
theorem partition_sum_insert {R : Type*} [AddCommMonoid R]
    (ha : a ∉ s) (H : Finset (Finset ι) → R) :
    (∑ Q : Finpartition (insert a s), H Q.parts) =
      ∑ Q : Finpartition s, (H (insert {a} Q.parts) +
        ∑ B ∈ Q.parts, H (insert (insert a B) (Q.parts.erase B))) := by
  classical
  calc
    _ = ∑ p : (Σ Q : Finpartition s, Option Q.parts), H (unmark ha p).parts := by
      exact Fintype.sum_equiv (finpartitionInsertEquiv ha) _ _ (fun Q => by
        change _ = H (unmark ha (mark ha Q)).parts
        rw [unmark_mark])
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro Q _
      rw [Fintype.sum_option]
      change H (insert {a} Q.parts) +
        (∑ B : Q.parts, H (insert (insert a B.val) (Q.parts.erase B.val))) = _
      rw [univ_eq_attach, sum_attach Q.parts
        (fun B => H (insert (insert a B) (Q.parts.erase B)))]

end SigmaModel.EuclidCumulants
