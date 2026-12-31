module

public import Phi44.Proofs.Foundations.GPPS.Support.ComplementLaw
import Phi44.Proofs.Foundations.GPPS.Support.Connection
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Preimage

/-! # Prescribed pairs before and after the first component is removed -/

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def pairMarkSet {k : ℕ} {V : Type} (e : Fin k × Bool ↪ V) : Finset V :=
  Finset.univ.map e

theorem mem_pairMarkSet {k : ℕ} {V : Type} (e : Fin k × Bool ↪ V) {x : V} :
    x ∈ pairMarkSet e ↔ x ∈ Set.range e := by
  simp [pairMarkSet, Set.mem_range]

theorem pairMarkSet_card {k : ℕ} {V : Type} (e : Fin k × Bool ↪ V) :
    (pairMarkSet e).card = 2 * k := by
  simp [pairMarkSet, mul_comm]

def prescribedPairs {k : ℕ} {V : Type} [Fintype V] (e : Fin k × Bool ↪ V)
    (q : CurrentPair V) : Prop :=
  ∀ i j : Fin k × Bool, IsingConnected Finset.univ (q.1 + q.2) (e i) (e j) ↔ i.1 = j.1

def pairTail {k : ℕ} {V : Type} (e : Fin (k + 1) × Bool ↪ V) : Fin k × Bool ↪ V :=
  ((Fin.succEmb k).prodMap (Function.Embedding.refl Bool)).trans e

theorem head_not_mem_pairTail {k : ℕ} {V : Type} (e : Fin (k + 1) × Bool ↪ V) (a : Bool) :
    e (0, a) ∉ pairMarkSet (pairTail e) := by
  rw [mem_pairMarkSet]
  rintro ⟨i, hi⟩
  have he := congrArg Prod.fst (e.injective hi)
  exact Fin.succ_ne_zero _ he

theorem pairMarkSet_split {k : ℕ} {V : Type} [DecidableEq V] (e : Fin (k + 1) × Bool ↪ V) :
    pairMarkSet e = {e (0, false), e (0, true)} ∪ pairMarkSet (pairTail e) := by
  ext x
  rw [Finset.mem_union, mem_pairMarkSet, mem_pairMarkSet]
  constructor
  · rintro ⟨⟨j, b⟩, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · left
      cases b
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact Or.inr ⟨(i, b), rfl⟩
  · rintro (hx | ⟨i, rfl⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(0, true), rfl⟩
    · exact ⟨(i.1.succ, i.2), rfl⟩

noncomputable def removeHeadMarks {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (e : Fin (k + 1) × Bool ↪ V) (A : Finset V)
    (hA : Disjoint A (pairMarkSet (pairTail e))) :
    Fin k × Bool ↪ Fin (Fintype.card V - A.card) := by
  let f := complementEmbedding A
  have he (i : Fin k × Bool) : pairTail e i ∈ Set.range f := by
    apply (mem_range_complementEmbedding A _).mpr
    exact fun hi => Finset.disjoint_left.mp hA hi ((mem_pairMarkSet _).mpr ⟨i, rfl⟩)
  exact ⟨fun i => (he i).choose, fun i j hij =>
    (pairTail e).injective ((he i).choose_spec.symm.trans ((congrArg f hij).trans (he j).choose_spec))⟩

theorem complementEmbedding_removeHeadMarks {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (e : Fin (k + 1) × Bool ↪ V) (A : Finset V)
    (hA : Disjoint A (pairMarkSet (pairTail e))) (i : Fin k × Bool) :
    complementEmbedding A (removeHeadMarks e A hA i) = pairTail e i := by
  unfold removeHeadMarks
  have h : pairTail e i ∈ Set.range (complementEmbedding A) :=
    (mem_range_complementEmbedding A _).mpr
      (fun hi => Finset.disjoint_left.mp hA hi ((mem_pairMarkSet _).mpr ⟨i, rfl⟩))
  exact h.choose_spec

theorem complementMarkSet_eq_tail {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (e : Fin (k + 1) × Bool ↪ V) (A : Finset V)
    (hx : e (0, false) ∈ A) (hy : e (0, true) ∈ A)
    (hA : Disjoint A (pairMarkSet (pairTail e))) :
    complementMarkSet A (pairMarkSet e) = pairMarkSet (removeHeadMarks e A hA) := by
  ext z
  rw [mem_pairMarkSet]
  simp only [complementMarkSet, Finset.mem_preimage]
  rw [pairMarkSet_split, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hz : complementEmbedding A z ∉ A :=
    (mem_range_complementEmbedding A _).mp ⟨z, rfl⟩
  constructor
  · rintro ((he | he) | h)
    · exact (hz (he.symm ▸ hx)).elim
    · exact (hz (he.symm ▸ hy)).elim
    · obtain ⟨i, hi⟩ := (mem_pairMarkSet _).mp h
      exact ⟨i, (complementEmbedding A).injective
        ((complementEmbedding_removeHeadMarks e A hA i).trans hi)⟩
  · rintro ⟨i, rfl⟩
    rw [complementEmbedding_removeHeadMarks]
    exact Or.inr ((mem_pairMarkSet _).mpr ⟨i, rfl⟩)

theorem prescribedPairs_of_component {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (e : Fin (k + 1) × Bool ↪ V) (q : CurrentPair V) {A : Finset V}
    (hcomp : component (q.1 + q.2) (e (0, false)) = A) (hy : e (0, true) ∈ A)
    (hA : Disjoint A (pairMarkSet (pairTail e)))
    (hpair : prescribedPairs (removeHeadMarks e A hA) (restrictPair (complementEmbedding A) q)) :
    prescribedPairs e q := by
  let n := q.1 + q.2
  let x := e (0, false)
  let f := complementEmbedding A
  let u := blockEmbedding A
  have hf z : z ∈ Set.range f ↔ z ∉ A := mem_range_complementEmbedding A z
  have hu z : z ∈ Set.range u ↔ z ∈ A := mem_range_blockEmbedding A
  have hf' z : z ∈ Set.range f ↔ z ∈ Aᶜ := (hf z).trans Finset.mem_compl.symm
  have hu' z : z ∈ Set.range u ↔ z ∉ Aᶜ := (hu z).trans (by simp)
  have hc : ∀ a ∈ A, ∀ b ∉ A, q.1 s(a, b) = 0 ∧ q.2 s(a, b) = 0 := by
    intro a ha b hb
    exact component_noCross_parts q.1 q.2 x a (hcomp.symm ▸ ha) b (hcomp.symm ▸ hb)
  have hback : gluePair f u (restrictPair f q) (restrictPair u q) = q :=
    (gluePair_flip u f _ _).trans (glue_restrictPair A u f hu hf' q hc)
  have hhead (b : Bool) : IsingConnected Finset.univ n x (e (0, b)) := by
    cases b
    · exact Relation.ReflTransGen.refl
    · exact mem_component.mp (hcomp.symm ▸ hy)
  have htail (i j : Fin k × Bool) :
      IsingConnected Finset.univ n (pairTail e i) (pairTail e j) ↔ i.1 = j.1 := by
    have hh := gluePair_connected Aᶜ f u hf' hu' (restrictPair f q) (restrictPair u q)
      (removeHeadMarks e A hA i) (removeHeadMarks e A hA j)
    rw [hback] at hh
    dsimp only [f] at hh
    simp only [complementEmbedding_removeHeadMarks] at hh
    exact hh.trans (hpair i j)
  have hcross (b : Bool) (i : Fin k × Bool) :
      ¬ IsingConnected Finset.univ n (e (0, b)) (pairTail e i) := by
    intro hi
    have hmem : pairTail e i ∈ A := hcomp ▸ mem_component.mpr ((hhead b).trans hi)
    exact Finset.disjoint_left.mp hA hmem ((mem_pairMarkSet _).mpr ⟨i, rfl⟩)
  rintro ⟨i, b⟩ ⟨j, c⟩
  change IsingConnected Finset.univ n (e (i, b)) (e (j, c)) ↔ i = j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · exact ⟨fun _ => rfl, fun _ => (isingConnected_symm (hhead b)).trans (hhead c)⟩
    · exact ⟨fun h => (hcross b (j', c) h).elim, fun h => (Fin.succ_ne_zero _ h.symm).elim⟩
  · refine Fin.cases ?_ (fun j' => ?_) j
    · exact ⟨fun h => (hcross c (i', b) (isingConnected_symm h)).elim,
        fun h => (Fin.succ_ne_zero _ h).elim⟩
    · exact (htail (i', b) (j', c)).trans ⟨congrArg Fin.succ, fun h => Fin.succ_inj.mp h⟩

end Phi44.Proofs.GPPSSupport
