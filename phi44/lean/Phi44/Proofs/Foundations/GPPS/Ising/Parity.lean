module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
public import Mathlib.Data.ZMod.Basic

/-! # Boundaries of labelled edge sets for GPPS (3.6) -/

@[expose] public section

open Finset
open scoped symmDiff

namespace Phi44.Proofs.Ising

variable {V E : Type}

theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

noncomputable def mark (T : Finset V) (x : V) : ZMod 2 := by
  classical
  exact if x ∈ T then 1 else 0

@[simp] theorem mark_empty (x : V) : mark ∅ x = 0 := by
  classical
  simp [mark]

theorem mark_symmDiff [DecidableEq V] (S T : Finset V) (x : V) :
    mark (S ∆ T) x = mark S x + mark T x := by
  classical
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
    simp [mark, Finset.mem_symmDiff, hs, ht, bit_add_self]

noncomputable def incidence (e : GPPS.Edge V) (x : V) : ZMod 2 := by
  classical
  exact if x ∈ e ∧ ¬ e.IsDiag then 1 else 0

private noncomputable def point (u x : V) : ZMod 2 := by
  classical
  exact if x = u then 1 else 0

private theorem incidence_pair (u v x : V) :
    incidence s(u, v) x = point u x + point v x := by
  classical
  by_cases hu : x = u <;> by_cases hv : x = v
  · subst u; subst v
    simp [incidence, point, bit_add_self]
  · have huv : u ≠ v := fun h => hv (hu.trans h)
    simp [incidence, point, Sym2.mem_iff, hu, huv]
  · have huv : u ≠ v := fun h => hu (hv.trans h.symm)
    simp [incidence, point, Sym2.mem_iff, hv, huv, Ne.symm huv]
  · simp [incidence, point, Sym2.mem_iff, hu, hv]

noncomputable def boundary (edge : E → GPPS.Edge V) (A : Finset E) (x : V) : ZMod 2 :=
  ∑ e ∈ A, incidence (edge e) x

theorem boundary_symmDiff [DecidableEq E] (edge : E → GPPS.Edge V) (A B : Finset E) (x : V) :
    boundary edge (A ∆ B) x = boundary edge A x + boundary edge B x := by
  classical
  let f := fun e => incidence (edge e) x
  have ha : (∑ e ∈ A \ B, f e) + (∑ e ∈ A ∩ B, f e) = ∑ e ∈ A, f e := by
    have he : A \ (A ∩ B) = A \ B := by ext x; simp only [mem_sdiff, mem_inter]; tauto
    simpa only [he] using sum_sdiff (f := f) (inter_subset_left : A ∩ B ⊆ A)
  have hb : (∑ e ∈ B \ A, f e) + (∑ e ∈ A ∩ B, f e) = ∑ e ∈ B, f e := by
    have he : B \ (A ∩ B) = B \ A := by ext x; simp only [mem_sdiff, mem_inter]; tauto
    simpa only [he] using sum_sdiff (f := f) (inter_subset_right : A ∩ B ⊆ B)
  have hd : Disjoint (A \ B) (B \ A) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  change (∑ e ∈ A ∆ B, f e) = _
  rw [Finset.symmDiff_def, sum_union hd]
  change _ = (∑ e ∈ A, f e) + (∑ e ∈ B, f e)
  rw [← ha, ← hb, add_add_add_comm, bit_add_self, add_zero]

/-- Reachability in the graph of allowed copies, on the full vertex type. -/
def reachable (edge : E → GPPS.Edge V) (H : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ e ∈ H, edge e = s(a, b)) u v

private theorem reachable_symm {edge : E → GPPS.Edge V} {H : Finset E} {u v : V}
    (h : reachable edge H u v) : reachable edge H v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, heq⟩ := hab
    exact (Relation.ReflTransGen.single ⟨e, he, heq.trans Sym2.eq_swap⟩).trans ih

private theorem component_eq {edge : E → GPPS.Edge V} {H : Finset E} {u v : V}
    (h : reachable edge H u v) (x : V) :
    reachable edge H x u ↔ reachable edge H x v :=
  ⟨fun hx => hx.trans h, fun hx => hx.trans (reachable_symm h)⟩

private theorem path_boundary {edge : E → GPPS.Edge V} {H : Finset E} {u v : V}
    (h : reachable edge H u v) :
    ∃ A ⊆ H, ∀ x, boundary edge A x = point u x + point v x := by
  classical
  induction h with
  | refl => exact ⟨∅, empty_subset _, fun x => by simp [boundary, bit_add_self]⟩
  | @tail a b _ hab ih =>
    obtain ⟨A, hA, hAb⟩ := ih
    obtain ⟨e, he, heq⟩ := hab
    refine ⟨A ∆ {e}, symmDiff_subset_union.trans (union_subset hA (singleton_subset_iff.mpr he)),
      fun x => ?_⟩
    rw [boundary_symmDiff, hAb]
    simp only [boundary, sum_singleton, heq, incidence_pair]
    rw [show (point u x + point a x) + (point a x + point b x) =
      point u x + (point a x + point a x) + point b x by ac_rfl,
      bit_add_self, add_zero]

private theorem sum_mark (T C : Finset V) : by
    classical
    exact ∑ x ∈ C, mark T x = ((C.filter fun x => x ∈ T).card : ZMod 2) := by
  classical
  simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem boundary_even {edge : E → GPPS.Edge V} {H A : Finset E} {T : Finset V}
    (hA : A ⊆ H) (hT : ∀ x, boundary edge A x = mark T x) (u : V) :
    by classical exact Even (T.filter (reachable edge H u)).card := by
  classical
  let W := T ∪ A.biUnion (fun e => (edge e).toFinset)
  let C := W.filter (reachable edge H u)
  have hsum : ∑ x ∈ C, boundary edge A x = 0 := by
    simp only [boundary]
    rw [sum_comm]
    refine sum_eq_zero fun e he => ?_
    have heW : ∀ x ∈ edge e, x ∈ W := fun x hx =>
      mem_union_right _ (mem_biUnion.mpr ⟨e, he, by simpa using hx⟩)
    revert heW
    generalize heq : edge e = b
    induction b using Sym2.ind with
    | _ v w =>
      intro heW
      have hv : v ∈ W := heW v (by simp)
      have hw : w ∈ W := heW w (by simp)
      have hr : reachable edge H v w :=
        Relation.ReflTransGen.single ⟨e, hA he, heq⟩
      have hiff : v ∈ C ↔ w ∈ C := by
        simpa [C, hv, hw] using component_eq hr u
      simp only [incidence_pair, sum_add_distrib, point, sum_ite_eq']
      by_cases h : v ∈ C
      · simp [h, hiff.mp h, bit_add_self]
      · simp [h, mt hiff.mpr h]
  simp_rw [hT] at hsum
  rw [sum_mark] at hsum
  have hfilter : C.filter (· ∈ T) = T.filter (reachable edge H u) := by
    ext x
    simp only [C, mem_filter]
    exact ⟨fun ⟨⟨_, hx⟩, ht⟩ => ⟨ht, hx⟩,
      fun ⟨ht, hx⟩ => ⟨⟨mem_union_left _ ht, hx⟩, ht⟩⟩
  rwa [hfilter, ZMod.natCast_eq_zero_iff_even] at hsum

private theorem component_even_all {edge : E → GPPS.Edge V} {H : Finset E} {T : Finset V}
    (h : by classical exact ∀ x ∈ T, Even (T.filter (reachable edge H x)).card) (u : V) :
    by classical exact Even (T.filter (reachable edge H u)).card := by
  classical
  by_cases hn : (T.filter (reachable edge H u)).Nonempty
  · obtain ⟨v, hv⟩ := hn
    obtain ⟨hvT, huv⟩ := mem_filter.mp hv
    have heq : reachable edge H u = reachable edge H v := by
      funext x
      exact propext ⟨fun hux => (reachable_symm huv).trans hux, fun hvx => huv.trans hvx⟩
    simpa only [heq] using h v hvT
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- A boundary is achievable exactly when its marks have even cardinality in
each component. Reachability is reflexive even at isolated vertices. -/
theorem exists_boundary_iff (edge : E → GPPS.Edge V) (H : Finset E) (T : Finset V) : by
    classical
    exact (∃ A ⊆ H, ∀ x, boundary edge A x = mark T x) ↔
      ∀ x ∈ T, Even (T.filter (reachable edge H x)).card := by
  classical
  refine ⟨fun ⟨A, hA, h⟩ x _ => boundary_even hA h x, fun h => ?_⟩
  have hall := component_even_all h
  clear h
  induction T using Finset.strongInduction with
  | _ T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨u, hu⟩ := hT
      let C := T.filter (reachable edge H u)
      have huC : u ∈ C := mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
      obtain ⟨v, hvC, hvu⟩ : ∃ v ∈ C, v ≠ u := by
        by_contra! h
        have he : C = {u} := eq_singleton_iff_unique_mem.mpr ⟨huC, h⟩
        have hp := hall u
        change Even C.card at hp
        simp [he] at hp
      have hv := (mem_filter.mp hvC).1
      have huv := (mem_filter.mp hvC).2
      let P : Finset V := {u, v}
      let T' := T \ P
      have hP : P ⊆ T := Finset.insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩
      have hsub : T' ⊂ T :=
        (ssubset_iff_of_subset sdiff_subset).mpr ⟨u, hu, by simp [P]⟩
      have hT' (x : V) : Even (T'.filter (reachable edge H x)).card := by
        have he : T'.filter (reachable edge H x) = T.filter (reachable edge H x) \
            P.filter (reachable edge H x) := by
          ext y
          simp only [T', mem_filter, mem_sdiff]
          tauto
        rw [he, card_sdiff_of_subset (filter_subset_filter _ hP)]
        by_cases hx : reachable edge H x u
        · have hvx := (component_eq huv x).mp hx
          have hp : P.filter (reachable edge H x) = P := by simp [P, hx, hvx]
          rw [hp]
          have hc : P.card = 2 := by simp [P, Ne.symm hvu]
          rw [hc]
          obtain ⟨k, hk⟩ := hall x
          exact ⟨k - 1, by omega⟩
        · have hvx := mt (component_eq huv x).mpr hx
          have hp : P.filter (reachable edge H x) = ∅ := by
            apply filter_eq_empty_iff.mpr
            intro y hy
            rcases mem_insert.mp hy with rfl | hy
            · exact hx
            · exact mem_singleton.mp hy ▸ hvx
          simpa only [hp, card_empty, Nat.sub_zero] using hall x
      obtain ⟨A, hA, hAb⟩ := ih T' hsub hT'
      obtain ⟨B, hB, hBb⟩ := path_boundary huv
      refine ⟨A ∆ B, symmDiff_subset_union.trans (union_subset hA hB), fun x => ?_⟩
      rw [boundary_symmDiff, hAb, hBb]
      by_cases hx : x = u
      · subst x
        simp [mark, point, T', P, hu, Ne.symm hvu]
      · by_cases hx' : x = v
        · subst x
          simp [mark, point, T', P, hv, hvu]
        · simp [mark, point, T', P, hx, hx']
    · rw [not_nonempty_iff_eq_empty.mp hT]
      exact ⟨∅, empty_subset _, fun x => by simp [boundary]⟩

end Phi44.Proofs.Ising
