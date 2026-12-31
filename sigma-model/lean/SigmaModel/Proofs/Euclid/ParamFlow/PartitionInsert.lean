module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Inserting a label in a partition for P2:L2627–2633.
The insertion equivalence is adapted from the sigma-model repository,
SigmaModel/Proofs/Bg/Gauss2/Cumulants/Insert.lean, itself adapted from
the formalization of the four-dimensional model, lean/Phi44/Proofs/Foundations/Fnd/Cumul/Insert.lean.
-/

public section

open Finset

namespace SigmaModel.EuclidParamFlowTools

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

/-- Partition sums can be differentiated by adjoining one occurrence. -/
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
      intro P _
      rw [Fintype.sum_option]
      change H (insert {a} P.parts) +
        (∑ B : P.parts, H (insert (insert a B.val) (P.parts.erase B.val))) = _
      rw [univ_eq_attach, sum_attach P.parts (fun B => H (insert (insert a B) (P.parts.erase B)))]

/-- Sum over directly differentiated labels and partitions of the remaining labels. -/
@[expose] def partialPartitionSum {R : Type*} [AddCommMonoid R] (s : Finset ι)
    (H : Finset ι → Finset (Finset ι) → R) : R :=
  ∑ D ∈ s.powerset, ∑ Q : Finpartition (s \ D), H D Q.parts

/-- A new label is direct, a new singleton response, or appended to a response block. -/
theorem partialPartitionSum_insert {R : Type*} [AddCommMonoid R]
    (ha : a ∉ s) (H : Finset ι → Finset (Finset ι) → R) :
    partialPartitionSum (insert a s) H =
      partialPartitionSum s (fun D Q => H (insert a D) Q +
        H D (insert {a} Q) + ∑ B ∈ Q, H D (insert (insert a B) (Q.erase B))) := by
  classical
  unfold partialPartitionSum
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  apply sum_congr rfl
  intro D hD
  have haD : a ∉ D := fun h => ha (mem_powerset.mp hD h)
  have ha' : a ∉ s \ D := fun h => ha (mem_sdiff.mp h).1
  have he : insert a s \ insert a D = s \ D := by
    rw [insert_sdiff_insert, sdiff_insert, erase_eq_of_notMem ha']
  have h1 := congrArg (fun B : Finset ι => ∑ Q : Finpartition B, H D Q.parts)
    (insert_sdiff_of_notMem s haD)
  have h2 := congrArg (fun B : Finset ι => ∑ Q : Finpartition B, H (insert a D) Q.parts) he
  rw [h1,h2,partition_sum_insert ha', ← sum_add_distrib]
  apply sum_congr rfl
  intro Q _
  ac_rfl

/-- Separate the term with no direct labels and exactly one response block. -/
theorem partialPartitionSum_split {R : Type*} [AddCommMonoid R]
    (J : Finset ι) (hJ : J.Nonempty) (H : Finset ι → Finset (Finset ι) → R) :
    partialPartitionSum J H =
      partialPartitionSum J (fun D Q => if D = ∅ ∧ Q = {J} then 0 else H D Q) +
        H ∅ {J} := by
  classical
  have heq (D : Finset ι) (Q : Finset (Finset ι)) :
      H D Q = (if D = ∅ ∧ Q = {J} then 0 else H D Q) +
        (if D = ∅ ∧ Q = {J} then H D Q else 0) := by
    split <;> simp_all
  unfold partialPartitionSum
  calc
    _ = ∑ D ∈ J.powerset, ∑ Q : Finpartition (J \ D),
        ((if D = ∅ ∧ Q.parts = {J} then 0 else H D Q.parts) +
          (if D = ∅ ∧ Q.parts = {J} then H D Q.parts else 0)) := by
      apply sum_congr rfl
      intro D _
      apply sum_congr rfl
      intro Q _
      exact heq D Q.parts
    _ = _ := by
      simp only [sum_add_distrib]
      congr 1
      rw [sum_eq_single_of_mem ∅ (empty_mem_powerset J)]
      · let Q0 : Finpartition (J \ ∅) :=
          Finpartition.indiscrete (by simpa using hJ.ne_empty)
        have hQ0 : Q0.parts = {J} := by simp [Q0,Finpartition.indiscrete_parts]
        rw [Fintype.sum_eq_single Q0]
        · simp [hQ0]
        · intro Q hQ
          have hn : Q.parts ≠ {J} := fun hh => hQ (Finpartition.ext (hh.trans hQ0.symm))
          simp [hn]
      · intro D _ hD
        simp [hD]

end SigmaModel.EuclidParamFlowTools
