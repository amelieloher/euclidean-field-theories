module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.Edge
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Current restrictions across a cut with no occupied crossing bond

The pointwise splitting behind the conditioned current sums in GPPS
Lemma 4.6, equation (4.1).
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def cutCurrent {V : Type} (A : Finset V) (n : Current V) : Current V := by
  classical
  exact n.filter (fun e => ∀ x ∈ e, x ∈ A)

private theorem cutCurrent_apply {V : Type} (A : Finset V) (n : Current V) (e : Edge V) :
    (by
      classical
      exact cutCurrent A n e = if ∀ x ∈ e, x ∈ A then n e else 0) := by
  classical
  rw [cutCurrent, Finsupp.filter_apply]

theorem cutCurrent_parts {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (n : Current V)
    (hcut : ∀ x ∈ A, ∀ y ∉ A, n s(x, y) = 0) :
    cutCurrent A n + cutCurrent Aᶜ n = n := by
  classical
  ext e
  obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
  simp only [Finsupp.add_apply, cutCurrent_apply, Finset.mem_compl]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [hx, hy]
  · simp [hx, hy, hcut x hx y hy]
  · simp [hx, hy, show n s(x, y) = 0 from Sym2.eq_swap ▸ hcut y hy x hx]
  · simp [hx, hy]

private theorem degree_cut_eq_zero {V : Type} (A : Finset V) (n : Current V)
    {x : V} (hx : x ∉ A) : degree (cutCurrent A n) x = 0 := by
  classical
  unfold degree
  apply Finset.sum_eq_zero
  intro e he
  have hh : ∀ y ∈ e, y ∈ A := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp he) (by rw [cutCurrent_apply, ite_eq_right hn])
  have hnot : x ∉ e := fun hm => hx (hh x hm)
  simp [hnot]

theorem cutCurrent_sources {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (n : Current V) (hcut : ∀ x ∈ A, ∀ y ∉ A, n s(x, y) = 0) :
    IsingSources S n ↔
      IsingSources (S ∩ A) (cutCurrent A n) ∧ IsingSources (S ∩ Aᶜ) (cutCurrent Aᶜ n) := by
  have he x : degree (cutCurrent A n) x + degree (cutCurrent Aᶜ n) x = degree n x := by
    rw [← degree_add, cutCurrent_parts A n hcut]
  have ha (x) (hx : x ∈ A) : degree (cutCurrent A n) x = degree n x := by
    simpa [degree_cut_eq_zero Aᶜ n (show x ∉ Aᶜ by simpa using hx)] using he x
  have hb (x) (hx : x ∉ A) : degree (cutCurrent Aᶜ n) x = degree n x := by
    simpa [degree_cut_eq_zero A n hx] using he x
  unfold IsingSources
  constructor
  · intro hn
    constructor <;> intro x <;> by_cases hx : x ∈ A
    · simpa [ha x hx, hx] using hn x
    · simp [degree_cut_eq_zero A n hx, hx]
    · simp [degree_cut_eq_zero Aᶜ n (show x ∉ Aᶜ by simpa using hx), hx]
    · simpa [hb x hx, hx] using hn x
  · rintro ⟨ha', hb'⟩ x
    by_cases hx : x ∈ A
    · simpa [ha x hx, hx] using ha' x
    · simpa [hb x hx, hx] using hb' x

theorem bondWeight_cut {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (K : Edge V → ℝ≥0) (n : Current V)
    (hcut : ∀ x ∈ A, ∀ y ∉ A, n s(x, y) = 0) :
    bondWeight K n = bondWeight K (cutCurrent A n) * bondWeight K (cutCurrent Aᶜ n) := by
  classical
  have hd : Disjoint (cutCurrent A n).support (cutCurrent Aᶜ n).support := by
    apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
    by_cases hx : x ∈ A
    · apply (Finsupp.mem_support_iff.mp hb)
      rw [cutCurrent_apply, ite_eq_right]
      exact fun he => (Finset.mem_compl.mp (he x (Sym2.mem_iff.mpr (Or.inl rfl)))) hx
    · apply (Finsupp.mem_support_iff.mp ha)
      rw [cutCurrent_apply, ite_eq_right]
      exact fun he => hx (he x (Sym2.mem_iff.mpr (Or.inl rfl)))
  conv_lhs => rw [← cutCurrent_parts A n hcut]
  unfold bondWeight
  exact Finsupp.prod_add_index_of_disjoint hd _

theorem isingWeight_cut {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (K : Edge V → ℝ≥0) (n : Current V)
    (hcut : ∀ x ∈ A, ∀ y ∉ A, n s(x, y) = 0) :
    isingWeight Finset.univ S K n = isingWeight Finset.univ (S ∩ A) K (cutCurrent A n) *
      isingWeight Finset.univ (S ∩ Aᶜ) K (cutCurrent Aᶜ n) := by
  classical
  have hs := cutCurrent_sources A S n hcut
  simp only [isingWeight, Finset.mem_univ, implies_true, ite_true]
  by_cases ha : IsingSources (S ∩ A) (cutCurrent A n) <;>
    by_cases hb : IsingSources (S ∩ Aᶜ) (cutCurrent Aᶜ n) <;>
    simp [hs, ha, hb, bondWeight_cut A K n hcut]

end Phi44.Proofs.GPPSSupport
