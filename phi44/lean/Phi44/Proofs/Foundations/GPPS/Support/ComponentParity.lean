module

public import Phi44.Proofs.Foundations.GPPS.Support.Explore
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Parity of the marked vertices in one current component

Each internal nondiagonal bond contributes twice to the sum of degrees.
In GPPS Lemma 4.7 this yields a path in the first current from a chosen
mark to another mark in its class.
-/

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem sum_degree_even {V : Type} (A : Finset V) (n : Current V)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0) : Even (∑ x ∈ A, degree n x) := by
  classical
  unfold degree Finsupp.sum
  rw [Finset.sum_comm]
  apply Finset.even_sum
  intro b hb
  obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective b
  by_cases hxy : x = y
  · simp [Sym2.mk_isDiag_iff, hxy]
  have hsd : n s(x, y) ≠ 0 := Finsupp.mem_support_iff.mp hb
  have he : x ∈ A ↔ y ∈ A := by
    constructor
    · intro hx
      by_contra hy
      exact hsd (hcut x hx y hy)
    · intro hy
      by_contra hx
      exact hsd (Sym2.eq_swap ▸ hcut y hy x hx)
  change Even (∑ z ∈ A, if z ∈ s(x, y) ∧ ¬ (s(x, y) : Edge V).IsDiag then n s(x, y) else 0)
  simp only [Sym2.mk_isDiag_iff, hxy, not_false_eq_true, and_true]
  rw [← Finset.sum_filter]
  by_cases hx : x ∈ A
  · have hy := he.mp hx
    have hh : A.filter (· ∈ s(x, y)) = {x, y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
      exact ⟨And.right, fun hz => ⟨hz.elim (fun h => h ▸ hx) (fun h => h ▸ hy), hz⟩⟩
    rw [hh, Finset.sum_pair hxy]
    exact ⟨_, rfl⟩
  · have hy : y ∉ A := fun hy => hx (he.mpr hy)
    have hh : A.filter (· ∈ s(x, y)) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, Sym2.mem_iff]
      rintro ⟨hz, rfl | rfl⟩ <;> contradiction
    rw [hh, Finset.sum_empty]
    exact Even.zero

public theorem component_sources_even {V : Type} [Fintype V] (S : Finset V)
    {n : Current V} (hn : IsingSources S n) (x : V) :
    (by classical exact Even (((component n x).filter (· ∈ S)).card)) := by
  classical
  have he := (Finset.even_sum_iff_even_card_odd (s := component n x) (degree n)).mp
    (sum_degree_even (component n x) n fun _ ha _ hb => component_noCross ha hb)
  have hh : (component n x).filter (fun z => Odd (degree n z)) =
      (component n x).filter (· ∈ S) := by
    ext z
    simp only [Finset.mem_filter, hn z]
  exact hh ▸ he

public theorem connected_other_source {V : Type} [Fintype V] (S : Finset V)
    {n : Current V} (hn : IsingSources S n) {x : V} (hx : x ∈ S) :
    ∃ y ∈ S, x ≠ y ∧ IsingConnected Finset.univ n x y := by
  classical
  by_contra he
  have hh : (component n x).filter (· ∈ S) = {x} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_component]
    constructor
    · rintro ⟨hz, hzs⟩
      by_contra hne
      exact he ⟨z, hzs, Ne.symm hne, hz⟩
    · rintro rfl
      exact ⟨Relation.ReflTransGen.refl, hx⟩
  have h := component_sources_even S hn x
  rw [hh, Finset.card_singleton] at h
  exact Nat.not_even_one h

end Phi44.Proofs.GPPSSupport
