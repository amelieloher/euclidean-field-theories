module

public import Phi44.Proofs.Foundations.GPPS.Ising.Parity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.BigOperators

/-! # Labelled copies at a fixed total current -/

@[expose] public section

open Finset
open scoped symmDiff

namespace Phi44.Proofs.Ising

open GPPS

variable {V : Type}

/-- An edge is available to a color if it is an ordinary bond in its volume. -/
def valid (U : Finset V) (e : Edge V) : Prop :=
  ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ U

abbrev Copy (n : Current V) := Σ e : n.support, Fin (n e.val)

abbrev Split (n : Current V) := (e : n.support) → Fin (n e.val + 1)

def copyEdge (n : Current V) (i : Copy n) : Edge V := i.1.val

noncomputable def allowed (U : Finset V) (n : Current V) : Finset (Copy n) := by
  classical
  exact univ.filter (fun i => valid U (copyEdge n i))

theorem reachable_allowed (U : Finset V) (n : Current V) (x y : V) :
    reachable (copyEdge n) (allowed U n) x y ↔ IsingConnected U n x y := by
  classical
  have hstep (a b : V) :
      (∃ i ∈ allowed U n, copyEdge n i = s(a, b)) ↔
      a ∈ U ∧ b ∈ U ∧ a ≠ b ∧ 0 < n s(a, b) := by
    constructor
    · rintro ⟨i, hi, he⟩
      have hv : valid U s(a, b) := he ▸ (mem_filter.mp hi).2
      have hn : 0 < n (copyEdge n i) :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp i.1.property)
      exact ⟨hv.2 a (by simp), hv.2 b (by simp),
        fun h => hv.1 (Sym2.mk_isDiag_iff.mpr h), he ▸ hn⟩
    · rintro ⟨ha, hb, hab, hn⟩
      let e : n.support := ⟨s(a, b), Finsupp.mem_support_iff.mpr hn.ne'⟩
      let i : Copy n := ⟨e, ⟨0, hn⟩⟩
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      change valid U s(a, b)
      refine ⟨mt Sym2.mk_isDiag_iff.mp hab, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ha
      · exact hb
  unfold reachable IsingConnected
  have hrel := funext fun a => funext fun b => propext (hstep a b)
  rw [hrel]

theorem exists_color_iff_pairing (U T : Finset V) (n : Current V) :
    (∃ A ⊆ allowed U n, ∀ x, boundary (copyEdge n) A x = mark T x) ↔ IsingPairing U T n := by
  classical
  rw [exists_boundary_iff, IsingPairing]
  have h (x : V) : reachable (copyEdge n) (allowed U n) x = IsingConnected U n x :=
    funext fun y => propext (reachable_allowed U n x y)
  simp_rw [h]

noncomputable def slice {n : Current V} (A : Finset (Copy n)) (e : n.support) :
    Finset (Fin (n e.val)) := by
  classical
  exact univ.filter (fun i => (⟨e, i⟩ : Copy n) ∈ A)

private theorem mem_slice {n : Current V} (A : Finset (Copy n)) (e : n.support)
    (i : Fin (n e.val)) : i ∈ slice A e ↔ (⟨e, i⟩ : Copy n) ∈ A := by
  classical
  simp [slice]

private theorem sigma_slice {n : Current V} (A : Finset (Copy n)) :
    univ.sigma (slice A) = A := by
  classical
  ext ⟨e, i⟩
  simp only [mem_sigma, mem_univ, true_and, mem_slice]

private theorem slice_sigma (n : Current V) (A : ∀ e : n.support, Finset (Fin (n e.val)))
    (e : n.support) : slice (univ.sigma A) e = A e := by
  classical
  ext i
  simp only [mem_slice, mem_sigma, mem_univ, true_and]

noncomputable def counts {n : Current V} (A : Finset (Copy n)) : Split n :=
  fun e => ⟨(slice A e).card, Nat.lt_succ_of_le (card_le_univ (slice A e) |>.trans_eq
    (Fintype.card_fin _))⟩

noncomputable def second (n : Current V) (q : Split n) : Current V := by
  classical
  exact Finsupp.onFinset n.support (fun e => if he : e ∈ n.support then (q ⟨e, he⟩).val else 0)
    (fun e h => by by_contra he; exact h (dite_eq_right he))

theorem second_apply_mem (n : Current V) (q : Split n) (e : n.support) :
    second n q e.val = (q e).val := by
  classical
  simp only [second, Finsupp.onFinset_apply, dite_eq_left e.property]

theorem second_apply_notMem (n : Current V) (q : Split n) (e : Edge V) (he : e ∉ n.support) :
    second n q e = 0 := by
  classical
  simp only [second, Finsupp.onFinset_apply, dite_eq_right he]

theorem second_le (n : Current V) (q : Split n) : second n q ≤ n := by
  classical
  intro e
  by_cases he : e ∈ n.support
  · rw [second_apply_mem n q ⟨e, he⟩]
    exact Nat.le_of_lt_succ (q ⟨e, he⟩).isLt
  · simp [second_apply_notMem n q e he]

theorem allowed_iff_counts (n : Current V) (A : Finset (Copy n)) (U : Finset V) :
    A ⊆ allowed U n ↔ ∀ e : n.support, ¬ valid U e.val → (counts A e).val = 0 := by
  classical
  constructor
  · intro h e he
    change (slice A e).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact he (mem_filter.mp (h ((mem_slice A e i).mp hi))).2
  · rintro h ⟨e, i⟩ hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra he
    have hz : slice A e = ∅ := card_eq_zero.mp (h e he)
    exact notMem_empty i (hz ▸ (mem_slice A e i).mpr hi)

private theorem degree_on_support (n m : Current V) (hm : m ≤ n) (x : V) :
    (degree m x : ZMod 2) = ∑ e : n.support, (m e.val : ZMod 2) * incidence e.val x := by
  classical
  have hsub : m.support ⊆ n.support := fun e he =>
    Finsupp.mem_support_iff.mpr (Nat.ne_of_gt
      (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)) (hm e)))
  unfold degree
  rw [Finsupp.sum_of_support_subset m hsub _ (fun e _ => by split <;> rfl)]
  rw [Nat.cast_sum, ← sum_attach]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : x ∈ e.val ∧ ¬ e.val.IsDiag <;> simp [incidence, he]

theorem sources_iff_mark (m : Current V) (T : Finset V) :
    IsingSources T m ↔ ∀ x, (degree m x : ZMod 2) = mark T x := by
  classical
  have hbit (a : ZMod 2) : a = 0 ∨ a = 1 := by
    have h := ZMod.val_lt a
    have ha : a.val = 0 ∨ a.val = 1 := by omega
    rcases ha with ha | ha
    · left
      rw [← ZMod.natCast_zmod_val a, ha, Nat.cast_zero]
    · right
      rw [← ZMod.natCast_zmod_val a, ha, Nat.cast_one]
  unfold IsingSources
  apply forall_congr'
  intro x
  rw [← ZMod.natCast_eq_one_iff_odd]
  by_cases hx : x ∈ T
  · simp [mark, hx]
  · simp only [mark, hx, ite_false, iff_false]
    exact ⟨fun h => (hbit _).resolve_right h, fun h => h ▸ zero_ne_one⟩

theorem degree_add_mod (n m : Current V) (x : V) :
    (degree (n + m) x : ZMod 2) = (degree n x : ZMod 2) + (degree m x : ZMod 2) := by
  classical
  have hn : n ≤ n + m := fun e => Nat.le_add_right _ _
  have hm : m ≤ n + m := fun e => Nat.le_add_left _ _
  rw [degree_on_support (n + m) (n + m) le_rfl, degree_on_support (n + m) n hn,
    degree_on_support (n + m) m hm, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by simp only [Finsupp.add_apply, Nat.cast_add, add_mul]

theorem boundary_counts (n : Current V) (A : Finset (Copy n)) (x : V) :
    boundary (copyEdge n) A x = (degree (second n (counts A)) x : ZMod 2) := by
  classical
  rw [degree_on_support n _ (second_le n _) x]
  have h := sigma_slice A
  conv_lhs => rw [← h]
  rw [boundary, sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  rw [second_apply_mem]
  simp only [copyEdge, sum_const, nsmul_eq_mul, counts]

private noncomputable def fiberEquiv (n : Current V) (q : Split n) :
    {A : Finset (Copy n) // counts A = q} ≃
      ((e : n.support) → (univ : Finset (Fin (n e.val))).powersetCard (q e).val) := by
  classical
  refine
    { toFun := fun A e => ⟨slice A.val e, mem_powersetCard.mpr ⟨subset_univ _,
        congrArg (fun r : Split n => (r e).val) A.property⟩⟩
      invFun := fun f => ⟨univ.sigma (fun e => (f e).val), ?_⟩
      left_inv := fun A => Subtype.ext (sigma_slice A.val)
      right_inv := fun f => funext fun e => Subtype.ext (slice_sigma n _ e) }
  funext e
  apply Fin.ext
  exact (congrArg Finset.card (slice_sigma n _ e)).trans (mem_powersetCard.mp (f e).property).2

/-- Each split occurs in as many labelings as the product of its binomial coefficients. -/
theorem card_counts (n : Current V) (q : Split n) : by
    classical
    exact Fintype.card {A : Finset (Copy n) // counts A = q} =
      ∏ e : n.support, (n e.val).choose (q e).val := by
  classical
  rw [Fintype.card_congr (fiberEquiv n q), Fintype.card_pi]
  exact prod_congr rfl fun e _ => by rw [Fintype.card_coe, card_powersetCard, card_univ,
    Fintype.card_fin]

end Phi44.Proofs.Ising
