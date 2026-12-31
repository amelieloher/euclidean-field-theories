module

public import Phi44.Proofs.Foundations.GPPS.Support.GluingClasses
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Sigma

/-! # Refining an even partition by pairs and recovering it by merges

Every class of even size has an enumeration by pairs. Merging two
refinement classes in the same target class strictly decreases the
number of target incidences missing from the refinement.
-/

namespace Phi44.Proofs.GPPSSupport

public theorem mergedClasses_equivalence {α : Type} {r : α → α → Prop}
    (hr : Equivalence r) (i j : α) : Equivalence (mergedClasses r i j) := by
  refine ⟨fun a => Or.inl (hr.refl a), ?_, ?_⟩
  · intro a b h
    rcases h with hab | h | h
    · exact Or.inl (hr.symm hab)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro a b c hab hbc
    rcases hab with hab | ⟨hia, hjb⟩ | ⟨hib, hja⟩ <;>
      rcases hbc with hbc | ⟨hib', hjc⟩ | ⟨hic, hjb'⟩
    · exact Or.inl (hr.trans hab hbc)
    · exact Or.inr (Or.inl ⟨hr.trans hib' (hr.symm hab), hjc⟩)
    · exact Or.inr (Or.inr ⟨hic, hr.trans hjb' (hr.symm hab)⟩)
    · exact Or.inr (Or.inl ⟨hia, hr.trans hjb hbc⟩)
    · exact Or.inr (Or.inl ⟨hia, hjc⟩)
    · exact Or.inl (hr.trans (hr.symm hia) hic)
    · exact Or.inr (Or.inr ⟨hr.trans hib hbc, hja⟩)
    · exact Or.inl (hr.trans (hr.symm hja) hjc)
    · exact Or.inr (Or.inr ⟨hic, hja⟩)

private noncomputable def relationPairs {α : Type} [Fintype α]
    (r : α → α → Prop) : Finset (α × α) := by
  classical
  exact Finset.univ.filter fun p => r p.1 p.2

private theorem mem_relationPairs {α : Type} [Fintype α]
    (r : α → α → Prop) (a b : α) :
    (a, b) ∈ relationPairs r ↔ r a b := by
  classical
  simp [relationPairs]

public theorem partition_from_merges {α : Type} [Fintype α] {r : α → α → Prop}
    (hr : Equivalence r) (P : (α → α → Prop) → Prop)
    (hmerge : ∀ s : α → α → Prop, Equivalence s → P s →
      ∀ i j, ¬ s i j → r i j → P (mergedClasses s i j))
    {s : α → α → Prop} (hs : Equivalence s) (hsub : ∀ a b, s a b → r a b)
    (hP : P s) : P r := by
  classical
  let d (s : α → α → Prop) := (relationPairs r \ relationPairs s).card
  induction s using (measure d).wf.induction with
  | h s ih =>
    by_cases h : ∀ a b, r a b → s a b
    · have he : s = r := funext fun a => funext fun b => propext ⟨hsub a b, h a b⟩
      exact he ▸ hP
    · push Not at h
      obtain ⟨i, j, hij, hn⟩ := h
      let s' := mergedClasses s i j
      have hR (a b : α) (hab : s' a b) : r a b := by
        rcases hab with hab | ⟨hia, hjb⟩ | ⟨hib, hja⟩
        · exact hsub a b hab
        · exact hr.trans (hr.symm (hsub i a hia)) (hr.trans hij (hsub j b hjb))
        · exact hr.symm (hr.trans (hr.symm (hsub i b hib)) (hr.trans hij (hsub j a hja)))
      have hstrict : relationPairs r \ relationPairs s' ⊂ relationPairs r \ relationPairs s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · rintro ⟨a, b⟩ hab
          obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hab
          exact Finset.mem_sdiff.mpr ⟨h₁, fun hh => h₂ ((mem_relationPairs _ _ _).mpr
            (Or.inl ((mem_relationPairs _ _ _).mp hh)))⟩
        · intro hEq
          have hp : (i, j) ∈ relationPairs r \ relationPairs s :=
            Finset.mem_sdiff.mpr ⟨(mem_relationPairs _ _ _).mpr hij,
              fun h => hn ((mem_relationPairs _ _ _).mp h)⟩
          have hmem : (i, j) ∈ relationPairs s' :=
            (mem_relationPairs _ _ _).mpr (Or.inr (Or.inl ⟨hs.refl _, hs.refl _⟩))
          exact (Finset.mem_sdiff.mp (hEq.symm ▸ hp)).2 hmem
      exact ih s' (Finset.card_lt_card hstrict) (mergedClasses_equivalence hs i j)
        hR (hmerge s hs hP i j hn hij)

/-- An even partition admits an enumeration in which the two labels with
any fixed first coordinate belong to the same class. -/
public theorem exists_pair_enumeration {α : Type} [Fintype α] {r : α → α → Prop}
    (hr : Equivalence r) (hEven : ∀ i : α,
      (by classical exact Even ((Finset.univ : Finset α).filter (r i)).card))
    {k : ℕ} (hk : Fintype.card α = 2 * k) :
    ∃ e : Fin k × Bool ≃ α, ∀ i : Fin k, r (e (i, false)) (e (i, true)) := by
  classical
  let s : Setoid α := ⟨r, hr⟩
  let Q := Quotient s
  let π : α → Q := Quotient.mk s
  let : Fintype Q := Fintype.ofSurjective π Quotient.mk_surjective
  let fiber (q : Q) := {a : α // π a = q}
  let : ∀ q : Q, Fintype (fiber q) := fun _ => Fintype.ofFinite _
  let n (q : Q) := Fintype.card (fiber q) / 2
  have hc (q : Q) : Fintype.card (fiber q) = n q * 2 := by
    refine Quotient.inductionOn q fun i => ?_
    have hf : (Finset.univ : Finset α).filter (fun a => π a = π i) =
        Finset.univ.filter (r i) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hr.symm (Quotient.exact h), fun h => Quotient.sound (hr.symm h)⟩
    have hcard : Fintype.card (fiber (π i)) = ((Finset.univ : Finset α).filter (r i)).card := by
      rw [Fintype.card_subtype (fun a => π a = π i), hf]
    have hev : Even (Fintype.card (fiber (π i))) := hcard.symm ▸ hEven i
    obtain ⟨a, ha⟩ := hev
    change Fintype.card (fiber (π i)) = Fintype.card (fiber (π i)) / 2 * 2
    omega
  let d (q : Q) : Fin (n q) × Bool ≃ fiber q :=
    Fintype.equivOfCardEq (by rw [hc q]; simp)
  let A := Σ q : Q, Fin (n q)
  let f : A × Bool ≃ α := (Equiv.sigmaProdDistrib (fun q => Fin (n q)) Bool).trans
    ((Equiv.sigmaCongrRight d).trans (Equiv.sigmaFiberEquiv π))
  have hf : Fintype.card A = k := by
    have h := Fintype.card_congr f
    rw [Fintype.card_prod, Fintype.card_bool, hk] at h
    omega
  let u := (Fintype.equivFinOfCardEq hf).symm
  let e : Fin k × Bool ≃ α := (Equiv.prodCongr u (Equiv.refl Bool)).trans f
  refine ⟨e, fun i => ?_⟩
  apply Quotient.exact (s := s)
  change π (e (i, false)) = π (e (i, true))
  have h (b : Bool) : π (e (i, b)) = (u i).1 :=
    (d (u i).1 ((u i).2, b)).property
  rw [h, h]

end Phi44.Proofs.GPPSSupport
