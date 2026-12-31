module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Inserting a label into the partition sum

Combinatorial identities for `JointCumulantDerivative` and `LeonovShiryaev`
at L6542–6554. Adapted from the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Cumul/Insert.lean`.

-/

open Finset

public section

namespace SigmaModel.Bg.Cumulants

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

section Algebra

variable {R : Type*} [CommRing R]

/-- The unweighted partition sum after adjoining an index. -/
theorem partitionProducts_insert (ha : a ∉ s) (M : Finset ι → R) :
    (∑ P : Finpartition (insert a s), ∏ B ∈ P.parts, M B) =
      M {a} * (∑ P : Finpartition s, ∏ B ∈ P.parts, M B) +
        ∑ P : Finpartition s, ∑ B ∈ P.parts, M (insert a B) * ∏ C ∈ P.parts.erase B, M C := by
  classical
  calc
    _ = ∑ p : (Σ P : Finpartition s, Option P.parts), ∏ B ∈ (unmark ha p).parts, M B := by
      exact Fintype.sum_equiv (finpartitionInsertEquiv ha) _ _ (fun P => by
        change _ = ∏ B ∈ (unmark ha (mark ha P)).parts, M B
        rw [unmark_mark])
    _ = _ := by
      rw [Fintype.sum_sigma, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro P _
      rw [Fintype.sum_option]
      change (∏ B ∈ insert {a} P.parts, M B) +
        (∑ B : P.parts, ∏ C ∈ insert (insert a B.val) (P.parts.erase B.val), M C) = _
      have hPa : {a} ∉ P.parts := fun h => not_mem_part ha P h (mem_singleton_self _)
      have hi (B : P.parts) : insert a B.val ∉ P.parts.erase B.val :=
        fun h => not_mem_part ha P (mem_of_mem_erase h) (mem_insert_self _ _)
      simp_rw [prod_insert hPa, prod_insert (hi _)]
      rw [univ_eq_attach, sum_attach P.parts (fun B => M (insert a B) * ∏ C ∈ P.parts.erase B, M C)]

private def cumulantCoeff (n : ℕ) : R := (-1 : R) ^ (n - 1) * (n - 1).factorial

private theorem cumulantCoeff_succ {n : ℕ} (hn : 0 < n) :
    cumulantCoeff (R := R) (n + 1) = -(n : R) * cumulantCoeff n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [cumulantCoeff, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [pow_succ]
  ring

/-- Adding an index to a nonempty family: the singleton term and the terms where
the index joins an existing block. -/
theorem partitionSum_insert (ha : a ∉ s) (hs : s.Nonempty) (M : Finset ι → R) :
    (∑ P : Finpartition (insert a s),
      (-1 : R) ^ (#P.parts - 1) * (#P.parts - 1).factorial * ∏ B ∈ P.parts, M B) =
    ∑ P : Finpartition s, (-1 : R) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
      (∑ B ∈ P.parts, (M (insert a B) - M {a} * M B) * ∏ C ∈ P.parts.erase B, M C) := by
  classical
  calc
    _ = ∑ p : (Σ P : Finpartition s, Option P.parts),
        cumulantCoeff (R := R) #(unmark ha p).parts * ∏ B ∈ (unmark ha p).parts, M B := by
      exact Fintype.sum_equiv (finpartitionInsertEquiv ha) _ _ (fun P => by
        change _ = cumulantCoeff (R := R) #(unmark ha (mark ha P)).parts *
          ∏ B ∈ (unmark ha (mark ha P)).parts, M B
        rw [unmark_mark]
        rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro P _
      rw [Fintype.sum_option]
      have hPa : {a} ∉ P.parts := fun h => not_mem_part ha P h (mem_singleton_self _)
      have hsP : 0 < #P.parts := by
        obtain ⟨x, hx⟩ := hs
        obtain ⟨B, hB, _⟩ := P.exists_mem hx
        exact card_pos.mpr ⟨B, hB⟩
      change cumulantCoeff (R := R) #(insert {a} P.parts) * (∏ B ∈ insert {a} P.parts, M B) +
        (∑ B : P.parts,
          cumulantCoeff (R := R) #(insert (insert a B.val) (P.parts.erase B.val)) *
            (∏ C ∈ insert (insert a B.val) (P.parts.erase B.val), M C)) =
        cumulantCoeff (R := R) #P.parts * ∑ B ∈ P.parts,
          (M (insert a B) - M {a} * M B) * ∏ C ∈ P.parts.erase B, M C
      have hi (B : P.parts) : insert a B.val ∉ P.parts.erase B.val :=
        fun h => not_mem_part ha P (mem_of_mem_erase h) (mem_insert_self _ _)
      rw [card_insert_of_notMem hPa, cumulantCoeff_succ hsP, prod_insert hPa]
      have hcard (B : P.parts) : #(insert (insert a B.val) (P.parts.erase B.val)) = #P.parts := by
        rw [card_insert_of_notMem (hi B), card_erase_add_one B.property]
      simp_rw [hcard, prod_insert (hi _)]
      rw [← mul_sum, univ_eq_attach, sum_attach P.parts
        (fun B => M (insert a B) * ∏ C ∈ P.parts.erase B, M C)]
      have hsum : (∑ B ∈ P.parts, M {a} * M B * ∏ C ∈ P.parts.erase B, M C) =
          (#P.parts : R) * (M {a} * ∏ C ∈ P.parts, M C) := by
        calc
          _ = ∑ _B ∈ P.parts, M {a} * ∏ C ∈ P.parts, M C := by
            apply sum_congr rfl
            intro B hB
            rw [mul_assoc, mul_prod_erase P.parts M hB]
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      simp_rw [sub_mul]
      rw [sum_sub_distrib, hsum]
      ring

end Algebra

section Derivative

variable {R : Type*} [RCLike R]

/-- The derivative of the partition sum when the derivative of each moment
is the covariance with one extra variable. -/
theorem hasDerivAt_partitionSum {m : R → Finset ι → R} {M : Finset ι → R}
    {t : R} (ha : a ∉ s) (hs : s.Nonempty)
    (hm : ∀ B ⊆ s, m t B = M B)
    (hd : ∀ B ⊆ s, HasDerivAt (fun r => m r B) (M (insert a B) - M {a} * M B) t) :
    HasDerivAt (fun r => ∑ P : Finpartition s,
        (-1 : R) ^ (#P.parts - 1) * (#P.parts - 1).factorial * ∏ B ∈ P.parts, m r B)
      (∑ P : Finpartition (insert a s),
        (-1 : R) ^ (#P.parts - 1) * (#P.parts - 1).factorial * ∏ B ∈ P.parts, M B) t := by
  classical
  rw [partitionSum_insert ha hs]
  apply HasDerivAt.fun_sum
  intro P _
  have h := (HasDerivAt.fun_finsetProd (u := P.parts)
    (fun B hB => hd B (P.le hB))).const_mul (cumulantCoeff (R := R) #P.parts)
  have he : (∑ B ∈ P.parts, (∏ C ∈ P.parts.erase B, m t C) • (M (insert a B) - M {a} * M B)) =
      ∑ B ∈ P.parts, (M (insert a B) - M {a} * M B) * ∏ C ∈ P.parts.erase B, M C := by
    apply sum_congr rfl
    intro B _
    rw [smul_eq_mul, mul_comm]
    congr 1
    apply prod_congr rfl
    exact fun C hC => hm C (P.le (mem_of_mem_erase hC))
  rw [he] at h
  exact h

end Derivative

end SigmaModel.Bg.Cumulants

