module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Locality of the numbered labels in sourceless tangling blocks -/

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS
open scoped ENNReal

private noncomputable def portKeys {V : Type} [Encodable V] (U : Finset V) : Finset ℕ := by
  classical
  exact (insert (none : Option V) (U.image some)).image Encodable.encode

private theorem mem_portKeys {V : Type} [Encodable V] {U : Finset V} {k : ℕ} :
    k ∈ portKeys U ↔ ∃ y : Option V, y.elim True (· ∈ U) ∧ Encodable.encode y = k := by
  classical
  unfold portKeys
  rw [Finset.mem_image]
  refine exists_congr fun y => and_congr_left' ?_
  cases y <;> simp

private theorem portKeys_mono {V : Type} [Encodable V] {U V' : Finset V} (h : V' ⊆ U) :
    portKeys V' ⊆ portKeys U := by
  intro k hk
  obtain ⟨y, hy, rfl⟩ := mem_portKeys.mp hk
  refine mem_portKeys.mpr ⟨y, ?_, rfl⟩
  cases y with
  | none => trivial
  | some z => exact h hy

private theorem sort_filter_mem (s t : Finset ℕ) (h : t ⊆ s) :
    s.sort.filter (fun k => decide (k ∈ t)) = t.sort := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ · : ℕ → ℕ → Prop))
  · exact (Finset.pairwise_sort s (· ≤ ·)).filter _
  · exact Finset.pairwise_sort t (· ≤ ·)
  · refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup s (· ≤ ·)).filter _)
      (Finset.sort_nodup t (· ≤ ·))).mpr ?_
    intro k
    simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨And.right, fun hk => ⟨h hk, hk⟩⟩

private noncomputable def portsAtKey {V : Type} [Encodable V] (n : Current (Option V))
    (x : V) (k : ℕ) : List (Port V) := by
  classical
  exact ((Encodable.decode (α := Option V) k).toList).flatMap fun y =>
    if y = some x then [] else (List.range (n s(some x, y))).map (fun i => .inl (y, i))

private theorem portList_as_flatMap {V : Type} [Encodable V] (U : Finset V)
    (n : Current (Option V)) (x : V) :
    portList U n 0 x = (portKeys U).sort.flatMap (portsAtKey n x) := by
  classical
  unfold portList
  simp only [Pi.zero_apply, List.range_zero, List.map_nil, List.append_nil]
  rw [List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  rfl

private theorem flatMap_filter_empty {α β : Type} (p : α → Bool) (f : α → List β) (L : List α)
    (h : ∀ a ∈ L, p a = false → f a = []) :
    L.flatMap f = (L.filter p).flatMap f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases ha : p a
    · simp [ha, ht, h a (List.mem_cons_self ..) ha]
    · simp [ha, ht]

/-- Passing to a larger volume leaves the numbered list unchanged when
all added incident counts vanish and the retained counts agree. -/
public theorem sourceless_portList_local {V : Type} [Encodable V] {U W : Finset V}
    (hWU : W ⊆ U) (x : V) (n m : Current (Option V))
    (hEq : ∀ y : Option V, y.elim True (· ∈ W) → n s(some x, y) = m s(some x, y))
    (hZero : ∀ y : Option V, y.elim True (· ∈ U) →
      ¬ y.elim True (· ∈ W) → n s(some x, y) = 0) :
    portList U n 0 x = portList W m 0 x := by
  classical
  rw [portList_as_flatMap, portList_as_flatMap]
  have hkey₀ (k : ℕ) (hk : k ∈ portKeys U) (hnot : k ∉ portKeys W) : portsAtKey n x k = [] := by
    obtain ⟨y, hy, rfl⟩ := mem_portKeys.mp hk
    have hy' : ¬ y.elim True (· ∈ W) := fun hmem => hnot (mem_portKeys.mpr ⟨y, hmem, rfl⟩)
    have hz : n s(some x, y) = 0 := hZero y hy hy'
    unfold portsAtKey
    rw [Encodable.encodek]
    by_cases hxy : y = some x <;> simp [hxy, hz]
  have hh := flatMap_filter_empty (fun k => decide (k ∈ portKeys W)) (portsAtKey n x)
    (portKeys U).sort fun k hk hz =>
      hkey₀ k ((Finset.mem_sort (· ≤ ·)).mp hk) (of_decide_eq_false hz)
  rw [hh, sort_filter_mem _ _ (portKeys_mono hWU)]
  apply List.flatMap_congr
  intro k hk
  obtain ⟨y, hy, rfl⟩ := mem_portKeys.mp ((Finset.mem_sort (· ≤ ·)).mp hk)
  simp only [portsAtKey, Encodable.encodek, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, hEq y hy]

/-- The matrix of a tangling in its actual port labels. -/
@[expose] public noncomputable def blockMatrix {V : Type} (L R : List (Port V))
    (p : LocalTangling L.length R.length) : ColouredPort V → ColouredPort V → Bool := by
  classical
  let index (v : ColouredPort V) : Option (Fin L.length ⊕ Fin R.length) :=
    if v.1 then
      let i := R.idxOf v.2
      if hi : i < R.length then some (.inr ⟨i, hi⟩) else none
    else
      let i := L.idxOf v.2
      if hi : i < L.length then some (.inl ⟨i, hi⟩) else none
  exact fun v w => match index v, index w with
    | some i, some j => p i j
    | _, _ => false

public theorem labelTanglings_block {V : Type} [Encodable V] {U : Finset V}
    {n m : Current (Option V)} (τ : LocalTanglings U n m 0 0) (x : U) :
    (labelTanglings U n m 0 0 τ).2 x.val =
      blockMatrix (portList U n 0 x) (portList U m 0 x) (τ x) := by
  funext p q
  simp only [labelTanglings, blockMatrix, x.property, dite_true]
  split_ifs <;> rfl

/-- Finite product summation of a separately imposed observation at each block. -/
public theorem sum_tanglingWeight_with_tests {V : Type} [Encodable V] (ρ : TanglingFamily)
    (U : Finset V) (n m : Current (Option V))
    (T : (x : U) → LocalTangling (portList U n 0 x).length (portList U m 0 x).length → Prop)
    [∀ x p, Decidable (T x p)] :
    (∑' τ : LocalTanglings U n m 0 0, (if ∀ x : U, T x (τ x) then tanglingWeight ρ U n m 0 0 τ else 0)) =
      ∏ x : U, ∑ p, if T x p then ρ _ _ p else 0 := by
  classical
  rw [tsum_fintype, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases h : ∀ x : U, T x (τ x)
  · rw [ite_eq_left h]
    simp only [h, ite_true, tanglingWeight]
  · obtain ⟨x, hx⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)).symm

end Phi44.Proofs.GPPSLimit
