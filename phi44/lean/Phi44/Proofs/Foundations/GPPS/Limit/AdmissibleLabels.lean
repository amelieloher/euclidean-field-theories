module

public import Phi44.Proofs.Foundations.GPPS.Limit.PortLists

/-! # Transporting admissible numbered tanglings to their actual labels -/

open scoped Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

/-- Translate a numbered port in a two-colour block to its actual label. -/
@[expose] public def taggedPort {V : Type} (L R : List (Port V)) :
    Fin L.length ⊕ Fin R.length → ColouredPort V
  | .inl i => (false, L.get i)
  | .inr i => (true, R.get i)

private theorem taggedPort_injective {V : Type} {L R : List (Port V)}
    (hL : L.Nodup) (hR : R.Nodup) : Function.Injective (taggedPort L R) := by
  have hg (A : List (Port V)) (hA : A.Nodup) : Function.Injective A.get := by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun p => A.idxOf p) h
    simpa [hA] using hh
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hg L hL (congrArg Prod.snd h))
    | inr j => exact Bool.noConfusion (congrArg Prod.fst h)
  | inr i =>
    cases j with
    | inl j => exact Bool.noConfusion (congrArg Prod.fst h)
    | inr j => exact congrArg Sum.inr (hg R hR (congrArg Prod.snd h))

/-- The actual labels are exactly the range of the numbering. -/
public theorem mem_range_taggedPort {V : Type} (L R : List (Port V)) (p : ColouredPort V) :
    p ∈ Set.range (taggedPort L R) ↔ p.2 ∈ (if p.1 then R else L) := by
  obtain ⟨c, p⟩ := p
  cases c <;> simp [Set.mem_range, Sum.exists, taggedPort, List.mem_iff_get]

/-- Pulling the actual matrix back by the numbering gives the microscopic
partition itself, including every diagonal entry. -/
public theorem blockMatrix_taggedPort {V : Type} {L R : List (Port V)} (hL : L.Nodup) (hR : R.Nodup)
    (t : LocalTangling L.length R.length) (i j : Fin L.length ⊕ Fin R.length) :
    blockMatrix L R t (taggedPort L R i) (taggedPort L R j) = t i j := by
  classical
  cases i <;> cases j <;> simp [blockMatrix, taggedPort, hL, hR]

/-- The property of a matrix restricted to the labels in a fixed set. -/
@[expose] public def AdmissibleMatrixOn (B : Set (ColouredPort Site))
    (M : ColouredPort Site → ColouredPort Site → Bool) : Prop :=
  Equivalence (fun p q : B => M p.val q.val = true) ∧
    ∀ p : B, ∀ c : Bool, ∃ s : Finset (ColouredPort Site),
      (↑s : Set (ColouredPort Site)) = {q | q ∈ B ∧ q.1 = c ∧ M p.val q = true} ∧ Even s.card

/-- The admissibility of a numbered tangling gives equivalence classes
with even numbers of labels of each colour after transport. -/
public theorem admissibleMatrixOn_of_admissible {L R : List (Port Site)}
    (hL : L.Nodup) (hR : R.Nodup) {t : LocalTangling L.length R.length} (ht : IsAdmissible t) :
    AdmissibleMatrixOn (Set.range (taggedPort L R)) (blockMatrix L R t) := by
  classical
  let f := taggedPort L R
  let B := Set.range f
  let e : (Fin L.length ⊕ Fin R.length) ≃ B :=
    Equiv.ofBijective (fun i => (⟨f i, ⟨i, rfl⟩⟩ : B))
      ⟨fun _ _ h => taggedPort_injective hL hR (congrArg Subtype.val h),
        fun p => by obtain ⟨i, hi⟩ := p.property; exact ⟨i, Subtype.ext hi⟩⟩
  have he (i : Fin L.length ⊕ Fin R.length) : (e i).val = f i := rfl
  have hr (i j : Fin L.length ⊕ Fin R.length) :
      blockMatrix L R t (e i).val (e j).val = t i j := blockMatrix_taggedPort hL hR t i j
  have hrel (p q : B) : blockMatrix L R t p.val q.val = t (e.symm p) (e.symm q) := by
    rw [← hr, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p
    rw [hrel]
    exact ht.1.refl _
  · intro p q
    simp only [hrel]
    exact ht.1.symm
  · intro p q r
    simp only [hrel]
    exact ht.1.trans
  intro p c
  let i := e.symm p
  cases c with
  | false =>
    let J := (Finset.univ : Finset (Fin L.length)).filter fun j => t i (.inl j) = true
    let l (j : Fin L.length) := f (.inl j)
    have hl : Function.Injective l := fun j k hjk => Sum.inl.inj (taggedPort_injective hL hR hjk)
    refine ⟨J.image l, ?_, ?_⟩
    · ext q
      simp only [Finset.mem_coe, Finset.mem_image, J, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨.inl j, rfl⟩, rfl, ?_⟩
        have hh := (hr i (.inl j)).trans hj
        have hip : e i = p := e.apply_symm_apply p
        rw [hip, he] at hh
        exact hh
      · rintro ⟨⟨j, rfl⟩, hc, hq⟩
        cases j with
        | inl j =>
          refine ⟨j, ?_, rfl⟩
          simpa only [hr, e.apply_symm_apply] using (show
            blockMatrix L R t (e i).val (e (.inl j)).val = true from by
              rw [e.apply_symm_apply, he]; exact hq)
        | inr j => exact Bool.noConfusion hc
    · rw [Finset.card_image_of_injective _ hl]
      exact (ht.2 i).1
  | true =>
    let J := (Finset.univ : Finset (Fin R.length)).filter fun j => t i (.inr j) = true
    let l (j : Fin R.length) := f (.inr j)
    have hl : Function.Injective l := fun j k hjk => Sum.inr.inj (taggedPort_injective hL hR hjk)
    refine ⟨J.image l, ?_, ?_⟩
    · ext q
      simp only [Finset.mem_coe, Finset.mem_image, J, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨.inr j, rfl⟩, rfl, ?_⟩
        have hh := (hr i (.inr j)).trans hj
        have hip : e i = p := e.apply_symm_apply p
        rw [hip, he] at hh
        exact hh
      · rintro ⟨⟨j, rfl⟩, hc, hq⟩
        cases j with
        | inl j => exact Bool.noConfusion hc
        | inr j =>
          refine ⟨j, ?_, rfl⟩
          simpa only [hr, e.apply_symm_apply] using (show
            blockMatrix L R t (e i).val (e (.inr j)).val = true from by
              rw [e.apply_symm_apply, he]; exact hq)
    · rw [Finset.card_image_of_injective _ hl]
      exact (ht.2 i).2

end Phi44.Proofs.GPPSLimit
