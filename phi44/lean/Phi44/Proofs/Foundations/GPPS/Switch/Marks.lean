module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
public import Phi44.Proofs.Foundations.GPPS.Lifts.Graph
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Microscopic volumes and the two lists of source marks

The shifted second list in GPPS (3.6), p. 30, is disjoint from the first
list at each ordinary site. At the single optional ghost, source parity adds
modulo two.
-/

open Filter
open scoped ENNReal symmDiff Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

/-- A microscopic induced volume with an optional ghost. -/
@[expose] public noncomputable def microVertices {V : Type} (U : Finset V) (N : ℕ) (ghost : Bool) :
    Finset (Option (V × Fin N)) := by
  classical
  exact if ghost then insert none ((microVolume U N).image some) else (microVolume U N).image some

@[simp] public theorem mem_microVertices_none {V : Type} (U : Finset V) (N : ℕ) (ghost : Bool) :
    none ∈ microVertices U N ghost ↔ ghost = true := by
  classical
  cases ghost <;> simp [microVertices]

@[simp] public theorem mem_microVertices_some {V : Type} (U : Finset V) {N : ℕ} (ghost : Bool)
    (x : V) (i : Fin N) : some (x, i) ∈ microVertices U N ghost ↔ x ∈ U := by
  classical
  cases ghost <;> simp [microVertices, microVolume]

/-- Inclusion of the two microscopic switching domains. -/
public theorem microVertices_mono {V : Type} {U U' : Finset V} {N : ℕ} {ghost ghost' : Bool}
    (hU : U' ⊆ U) (hg : ghost' = true → ghost = true) :
    microVertices U' N ghost' ⊆ microVertices U N ghost := by
  rintro (_ | ⟨x, i⟩) h
  · exact (mem_microVertices_none U N ghost).mpr (hg ((mem_microVertices_none U' N ghost').mp h))
  · exact (mem_microVertices_some U ghost x i).mpr (hU ((mem_microVertices_some U' ghost' x i).mp h))

/-- The list of moment marks after shifting its ordinary indices by `O`.
The ghost is present in the list exactly for odd total ordinary degree. -/
@[expose] public noncomputable def microMarks {V : Type} (U : Finset V) (N : ℕ) (ghost : Bool)
    (O A : Moment V) : Finset (Option (V × Fin N)) := by
  classical
  exact (microVertices U N ghost).filter fun z =>
    match z with
    | none => Odd (∑ x ∈ U, A x)
    | some (x, i) => O x ≤ i.val ∧ i.val < O x + A x

@[simp] public theorem mem_microMarks_none {V : Type} (U : Finset V) (N : ℕ) (ghost : Bool)
    (O A : Moment V) : none ∈ microMarks U N ghost O A ↔
      ghost = true ∧ Odd (∑ x ∈ U, A x) := by
  classical
  simp [microMarks]

@[simp] public theorem mem_microMarks_some {V : Type} (U : Finset V) {N : ℕ} (ghost : Bool)
    (O A : Moment V) (x : V) (i : Fin N) : some (x, i) ∈ microMarks U N ghost O A ↔
      x ∈ U ∧ O x ≤ i.val ∧ i.val < O x + A x := by
  classical
  simp [microMarks]

public theorem microMarks_subset {V : Type} (U : Finset V) (N : ℕ) (ghost : Bool)
    (O A : Moment V) : microMarks U N ghost O A ⊆ microVertices U N ghost := by
  classical
  exact Finset.filter_subset _ _

private theorem sum_eq_of_supported {V : Type} {U U' : Finset V} {B : Moment V}
    (hU : U' ⊆ U) (hB : ∀ x ∉ U', B x = 0) : (∑ x ∈ U, B x) = ∑ x ∈ U', B x :=
  (Finset.sum_subset hU fun x _ hx => hB x hx).symm

/-- The symmetric difference in (3.6) is the merged source list. A ghost
marked by both colour lists disappears from the merged list. -/
public theorem microMarks_switch {V : Type} {U U' : Finset V} {N : ℕ} {ghost ghost' : Bool}
    {A B : Moment V} (hU : U' ⊆ U) (hg : ghost' = true → ghost = true)
    (hB : ∀ x ∉ U', B x = 0) (hBpar : ghost' = false → Even (∑ x ∈ U', B x)) :
    by
      classical
      exact microMarks U N ghost 0 A ∆ microMarks U' N ghost' A B =
        microMarks U N ghost 0 (A + B) := by
  classical
  ext z
  rw [Finset.mem_symmDiff]
  cases z with
  | none =>
    simp only [mem_microMarks_none, Pi.add_apply, Finset.sum_add_distrib, sum_eq_of_supported hU hB,
      Nat.odd_iff]
    cases ghost <;> cases ghost'
    · simp
    · simp at hg
    · have hp := Nat.even_iff.mp (hBpar rfl)
      simp only [true_and]
      omega
    · simp only [true_and]
      omega
  | some z =>
    obtain ⟨x, i⟩ := z
    simp only [mem_microMarks_some, Pi.zero_apply, Pi.add_apply, zero_le, zero_add, true_and]
    by_cases hx : x ∈ U'
    · have hy := hU hx
      simp only [hx, hy, true_and]
      omega
    · simp [hx, hB x hx]

private theorem sum_degree_even {X : Type} (D : Finset X) (n : Current X)
    (hD : ∀ e ∈ n.support, ∀ x ∈ e, x ∈ D) : Even (∑ x ∈ D, degree n x) := by
  classical
  unfold degree Finsupp.sum
  rw [Finset.sum_comm]
  apply Finset.even_sum
  intro e he
  by_cases hd : e.IsDiag
  · simp [hd]
  · have hh (x : X) : (if x ∈ e ∧ ¬ e.IsDiag then n e else 0) =
        if x ∈ e.toFinset then n e else 0 := by
      simp [Sym2.mem_toFinset, hd]
    have hsub : e.toFinset ⊆ D := fun x hx => hD e he x (Sym2.mem_toFinset.mp hx)
    simp_rw [hh]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.sum_const, nsmul_eq_mul, Sym2.card_toFinset_of_not_isDiag _ hd]
    exact ⟨n e, two_mul _⟩

private theorem card_blockMarks {N o k : ℕ} (h : o + k ≤ N) :
    (blockMarks N o k).card = k := by
  let e : Fin k ↪ Fin N :=
    ⟨fun i => ⟨o + i.val, by have := i.isLt; omega⟩,
      fun i j he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  have he : blockMarks N o k = Finset.univ.map e := by
    ext x
    simp only [blockMarks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x.val - o, by omega⟩, Fin.ext (Nat.add_sub_of_le hx)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem ordinary_mark_count {V : Type} (U : Finset V) (N : ℕ) (O A : Moment V)
    (hN : ∀ x ∈ U, O x + A x ≤ N) :
    by
      classical
      exact ((microVolume U N).filter
        (fun z => O z.1 ≤ z.2.val ∧ z.2.val < O z.1 + A z.1)).card = ∑ x ∈ U, A x := by
  classical
  let M := (microVolume U N).filter (fun z => O z.1 ≤ z.2.val ∧ z.2.val < O z.1 + A z.1)
  have he : M = U.biUnion fun x => (blockMarks N (O x) (A x)).image (Prod.mk x) := by
    ext ⟨x, i⟩
    simp [M, microVolume, blockMarks]
  change M.card = _
  rw [he, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x hx => by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_blockMarks (hN x hx)]
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hz'
    exact hxy (Prod.mk.inj he).1.symm

/-- On a loopless current supported in the microscopic volume, ordinary
source parity determines the ghost source. -/
public theorem isingSources_microMarks_iff {V : Type} (U : Finset V) (N : ℕ) (ghost : Bool)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N)
    (n : Current (Option (V × Fin N)))
    (hn : Lifts.Supported (microVolume U N) ghost n) :
    IsingSources (microMarks U N ghost O A) n ↔
      ∀ x i, Odd (degree n (some (x, i))) ↔
        x ∈ U ∧ O x ≤ i.val ∧ i.val < O x + A x := by
  classical
  refine ⟨fun h x i => (h _).trans (mem_microMarks_some U ghost O A x i), fun h z => ?_⟩
  cases z with
  | some z => exact (h z.1 z.2).trans (mem_microMarks_some U ghost O A z.1 z.2).symm
  | none =>
    rw [mem_microMarks_none]
    cases ghost
    · have hzero : degree n none = 0 := by
        unfold degree Finsupp.sum
        refine Finset.sum_eq_zero fun e he => ite_eq_right fun h => ?_
        exact Bool.false_ne_true ((hn e he).2 none h.1)
      simp [hzero]
    · have hD (e : Edge (Option (V × Fin N))) (he : e ∈ n.support)
          (x : Option (V × Fin N)) (hx : x ∈ e) : x ∈ microVertices U N true := by
        cases x with
        | none => exact (mem_microVertices_none U N true).mpr rfl
        | some z =>
          have hh := (hn e he).2 (some z) hx
          apply (mem_microVertices_some U true z.1 z.2).mpr
          simpa [Lifts.InVolume, microVolume] using hh
      have ht := sum_degree_even (microVertices U N true) n hD
      have he : (∑ z ∈ microVertices U N true, degree n z) =
          degree n none + ∑ z ∈ microVolume U N, degree n (some z) := by
        simp [microVertices, Finset.sum_image]
      rw [he, Nat.even_add] at ht
      have hpar : Odd (∑ z ∈ microVolume U N, degree n (some z)) ↔ Odd (∑ x ∈ U, A x) := by
        have hf : (microVolume U N).filter (fun z => Odd (degree n (some z))) =
            (microVolume U N).filter (fun z => O z.1 ≤ z.2.val ∧ z.2.val < O z.1 + A z.1) := by
          ext ⟨x, i⟩
          simp only [Finset.mem_filter, h x i, microVolume, Finset.mem_product, Finset.mem_univ,
            and_true]
          tauto
        rw [Finset.odd_sum_iff_odd_card_odd, hf, ordinary_mark_count U N O A hN]
      simp only [true_and]
      rw [← hpar, ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, ht]

end Phi44.Proofs.GPPS.Switch
