module

public import Phi44.Proofs.Foundations.GPPS.Lifts.Split
public import Phi44.Proofs.Foundations.GPPS.Lifts.Counting
public import Phi44.Proofs.Foundations.GPPS.Lifts.BlockWeights
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Collecting the labeled endpoints of exterior bonds by site -/

open Finset Phi44.GPPS
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPS.Lifts

variable {V : Type} {N : ℕ} {U : Finset V} {ghost : Bool} {n : Current (Option V)}

/-- There is one port for each copy of an incident exterior bond. -/
public abbrev Endpoints (n : Current (Option V)) (x : V) :=
  Σ e : {e : n.support // some x ∈ e.val}, Fin (n e.val.val)

private theorem card_endpoints (hn : Supported U ghost n) (x : V) : by
  classical
  exact Fintype.card (Endpoints n x) = degree n (some x) := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold degree Finsupp.sum
  rw [← sum_attach n.support]
  calc
    _ = ∑ e ∈ univ.filter (fun e : n.support => some x ∈ e.val), n e.val :=
      (Finset.sum_subtype (univ.filter fun e : n.support => some x ∈ e.val)
        (p := fun e => some x ∈ e.val) (fun e => by simp) (fun e => n e.val)).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : some x ∈ e.val <;> simp [he, (hn e.val e.property).1]

public noncomputable def portsEquiv (hn : Supported U ghost n) (x : V) :
    Endpoints n x ≃ Fin (degree n (some x)) := by
  classical
  exact Fintype.equivFinOfCardEq (card_endpoints hn x)

/-- A word specifies the microscopic bond carrying each labeled copy. -/
public abbrev Words (N : ℕ) (n : Current (Option V)) :=
  (e : n.support) → Fin (n e.val) → Fiber N e.val

@[expose] public noncomputable def siteWord (hn : Supported U ghost n) (w : Words N n)
    (x : V) (p : Endpoints n x) : Fin N :=
  fiberEquiv _ (hn p.1.val.val p.1.val.property).1 (w p.1.val p.2)
    ⟨some x, p.1.property⟩

private noncomputable def assembleWord (hn : Supported U ghost n)
    (a : (x : U) → Endpoints n x.val → Fin N) : Words N n := by
  intro e j
  refine (fiberEquiv (N := N) e.val (hn e.val e.property).1).symm ?_
  rintro ⟨_ | x, hx⟩
  · exact PUnit.unit
  · exact a ⟨x, (hn e.val e.property).2 _ hx⟩ ⟨⟨e, hx⟩, j⟩

/-- Assignments of microscopic bonds can be counted as independent choices at
the ordinary sites, since the ghost's microscopic endpoint is unique. -/
public noncomputable def wordEquiv (hn : Supported U ghost n) :
    Words N n ≃ ((x : U) → Fin (degree n (some x.val)) → Fin N) := by
  let e : Words N n ≃ ((x : U) → Endpoints n x.val → Fin N) :=
    { toFun := fun w x => siteWord hn w x.val
      invFun := assembleWord hn
      left_inv := by
        intro w
        funext e j
        apply (fiberEquiv e.val (hn e.val e.property).1).injective
        unfold assembleWord
        rw [Equiv.apply_symm_apply]
        funext p
        rcases p with ⟨_ | x, hx⟩
        · exact Subsingleton.elim (α := PUnit) _ _
        · rfl
      right_inv := by
        intro a
        funext x p
        obtain ⟨⟨e, he⟩, j⟩ := p
        let E := fiberEquiv (N := N) e.val (hn e.val e.property).1
        change E ((E.symm) _) ⟨some x.val, he⟩ = _
        rw [Equiv.apply_symm_apply] }
  exact e.trans (Equiv.piCongrRight fun x => Equiv.arrowCongr (portsEquiv hn x.val) (Equiv.refl _))

public theorem wordEquiv_ports (hn : Supported U ghost n) (w : Words N n)
    (x : U) (p : Endpoints n x.val) :
    wordEquiv hn w x (portsEquiv hn x.val p) = siteWord hn w x.val p := by
  simp [wordEquiv, Equiv.arrowCongr]

/-- Finitely supported form of the word histogram on one exterior bundle. -/
public noncomputable def wordCounts (hn : Supported U ghost n) (w : Words N n)
    (e : n.support) : Fiber N e.val →₀ ℕ := by
  classical
  let : Finite (Fiber N e.val) := fiberFinite e.val (hn e.val e.property).1
  let : Fintype (Fiber N e.val) := Fintype.ofFinite _
  exact Finsupp.equivFunOnFinite.symm (histogram (w e))

public theorem wordCounts_apply (hn : Supported U ghost n) (w : Words N n)
    (e : n.support) (b : Fiber N e.val) : by
    classical
    let : Finite (Fiber N e.val) := fiberFinite e.val (hn e.val e.property).1
    let : Fintype (Fiber N e.val) := Fintype.ofFinite _
    exact wordCounts hn w e b = histogram (w e) b := by
  classical
  rfl

private theorem histogram_filter {X : Type} [Fintype X] {k : ℕ}
    (f : Fin k → X) (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then histogram f x else 0) = (univ.filter fun j => P (f j)).card := by
  classical
  rw [← Finset.sum_filter]
  simpa only [histogram, Finset.mem_filter, Finset.mem_univ, true_and] using
    Finset.sum_card_fiberwise_eq_card_filter univ (univ.filter P) f

public theorem extDegree_word (hn : Supported U ghost n) (w : Words N n)
    (x : U) (i : Fin N) : by
    classical
    exact extDegree (wordCounts hn w) x.val i = histogram (wordEquiv hn w x) i := by
  classical
  have hh (e : n.support) :
      (wordCounts hn w e).sum (fun b k => if inBlock x.val i ∈ b.val then k else 0) =
        (univ.filter fun j => inBlock x.val i ∈ (w e j).val).card := by
    let : Finite (Fiber N e.val) := fiberFinite e.val (hn e.val e.property).1
    let : Fintype (Fiber N e.val) := Fintype.ofFinite _
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp_rw [wordCounts_apply]
    exact histogram_filter (w e) (fun b => inBlock x.val i ∈ b.val)
  unfold extDegree
  simp_rw [hh]
  let P (e : n.support) := some x.val ∈ e.val
  have hzero (e : n.support) (he : ¬ P e) :
      (univ.filter fun j => inBlock x.val i ∈ (w e j).val).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    apply he
    change some x.val ∈ e.val
    rw [← (w e j).property]
    exact Sym2.mem_map.mpr ⟨inBlock x.val i, hj, rfl⟩
  have heq : (∑ e : n.support, (univ.filter fun j => inBlock x.val i ∈ (w e j).val).card) =
      ∑ e : {e : n.support // P e}, (univ.filter fun j => siteWord hn w x.val ⟨e, j⟩ = i).card := by
    let F (e : n.support) := (univ.filter fun j => inBlock x.val i ∈ (w e j).val).card
    calc
      _ = ∑ e ∈ univ.filter P, F e := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun e _ => by
          by_cases he : P e
          · exact (ite_eq_left he).symm
          · rw [ite_eq_right he]; exact hzero e he
      _ = ∑ e : {e : n.support // P e}, F e.val :=
        Finset.sum_subtype (univ.filter P) (fun e => by simp) F
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        unfold F
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fiberEquiv_mem (hn e.val.val e.val.property).1 (w e.val j)
          ⟨some x.val, e.property⟩ i
  rw [heq]
  have hr : (∑ e : {e : n.support // P e}, (univ.filter
      fun j => siteWord hn w x.val ⟨e, j⟩ = i).card) =
      (univ.filter fun p : Endpoints n x.val => siteWord hn w x.val p = i).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact (Fintype.sum_sigma' _).symm
  rw [hr, histogram, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  exact Fintype.sum_equiv (portsEquiv hn x.val) _ _ fun p => by simp [wordEquiv_ports]

private theorem histogram_injective {X : Type} {k : ℕ} (f : Fin k → X) :
    (∀ x, histogram f x ≤ 1) ↔ Function.Injective f := by
  classical
  unfold histogram
  constructor
  · intro h j k hj
    exact Finset.card_le_one_iff.mp (h (f k))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · intro h x
    apply Finset.card_le_one_iff.mpr
    intro j k hj hk
    exact h ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)

private theorem histogram_avoids {X : Type} {k : ℕ} (f : Fin k → X) (P : X → Prop) :
    (∀ x, P x → histogram f x = 0) ↔ ∀ j, ¬ P (f j) := by
  classical
  simp only [histogram, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies]
  exact ⟨fun h j hj => h (f j) hj rfl, fun h x hx j hj => h j (hj.symm ▸ hx)⟩

/-- The good-lift event at each block is precisely injectivity and avoidance
for its list of assigned endpoint indices. -/
public theorem word_good (hn : Supported U ghost n) (A : Moment V) (w : Words N n) :
    ExtGood A (wordCounts hn w) U ↔
      ∀ x : U, GoodEndpoints (blockMarks N 0 (A x.val)) (wordEquiv hn w x) := by
  classical
  unfold ExtGood
  simp_rw [extDegree_word]
  apply forall_congr'
  intro x
  rw [forall_and, histogram_injective, histogram_avoids]
  simp [GoodEndpoints, blockMarks]

public theorem word_marks (hn : Supported U ghost n) (A : Moment V) (w : Words N n) (x : U) :
    internalMarks A (wordCounts hn w) x.val =
      toggleMarks (blockMarks N 0 (A x.val)) (wordEquiv hn w x) := by
  classical
  ext i
  simp only [internalMarks, toggleMarks, Finset.mem_filter, Finset.mem_univ, true_and,
    extDegree_word hn w]
  have he : (if i ∈ blockMarks N 0 (A x.val) then 1 else 0) =
      (if i.val < A x.val then 1 else 0) := by simp [blockMarks]
  have hf : histogram (wordEquiv hn w x) i =
      (univ.filter fun j => wordEquiv hn w x j = i).card := by
    unfold histogram
    congr 1
    ext j
    simp
  rw [he, hf]

end Phi44.Proofs.GPPS.Lifts
