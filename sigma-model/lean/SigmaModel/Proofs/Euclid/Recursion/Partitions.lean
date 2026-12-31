module

public import SigmaModel.Defs.Euclid.TreeRecursion
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Budgets and component sums for the positive response recursion
P2:L2627–2641. Removing the linear term makes each subgroup smaller and gives
the precise integer budget in the Hölder induction.
-/

public section

open Finset
open scoped NNReal

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {L : Type} [DecidableEq L]

theorem part_nonempty {s : Finset L} (P : Finpartition s) (E : P.parts) :
    E.1.Nonempty := nonempty_iff_ne_empty.mpr (P.ne_empty E.2)

/-- The cardinality budgets of all blocks sum to twice the original size
minus the number of blocks. -/
theorem part_budget {s : Finset L} (P : Finpartition s) :
    (∑ E : P.parts, (2 * E.1.card - 1 : ℕ)) + P.parts.card = 2 * s.card := by
  have h (E : P.parts) : 2 * E.1.card - 1 + 1 = 2 * E.1.card := by
    have := (part_nonempty P E).card_pos
    omega
  have he := sum_congr (s₁ := (univ : Finset P.parts)) rfl (fun E _ => h E)
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_coe,
    univ_eq_attach, sum_attach] at he
  simpa [P.sum_card_parts] using he

theorem part_card_lt {J D : Finset L} (hD : D ⊆ J)
    (P : Finpartition (J \ D)) (he : ¬ (D = ∅ ∧ P.parts = {J})) (E : P.parts) :
    E.1.card < J.card := by
  have hsub : E.1 ⊆ J := (P.le E.2).trans sdiff_subset
  by_contra! h
  have hE := eq_of_subset_of_card_le hsub h
  have hD0 : D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have : i ∈ J \ D := P.le E.2 (hE.symm ▸ hD hi)
    exact (mem_sdiff.mp this).2 hi
  have hP : P.parts = {J} := by
    ext B
    constructor
    · intro hB
      have hBsub : B ⊆ J := (P.le hB).trans sdiff_subset
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (P.ne_empty hB)
      exact mem_singleton.mpr
        ((P.eq_of_mem_parts hB E.2 hi (hE.symm ▸ hBsub hi)).trans hE)
    · intro hB
      exact (mem_singleton.mp hB).trans hE.symm ▸ E.2
  exact he ⟨hD0, hP⟩

theorem response_budget {J D : Finset L} (hJ : J.Nonempty) (hD : D ⊆ J)
    (P : Finpartition (J \ D)) (he : ¬ (D = ∅ ∧ P.parts = {J})) :
    1 + (∑ E : P.parts, (2 * E.1.card - 1 : ℕ)) ≤ 2 * J.card - 1 := by
  have hP := part_budget P
  rw [card_sdiff_of_subset hD] at hP
  have hDj := card_le_card hD
  have hJp := hJ.card_pos
  by_cases hD0 : D = ∅
  · subst D
    simp only [card_empty, Nat.sub_zero] at hP
    have htwo : 2 ≤ P.parts.card := by
      by_contra! h
      have hne := P.parts_nonempty (by simpa using hJ.ne_empty)
      obtain ⟨E, hE⟩ := hne
      have he' := part_card_lt (empty_subset J) P he ⟨E,hE⟩
      have hsingle : P.parts = {E} := by
        symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hE)
        simpa using (show P.parts.card ≤ 1 by omega)
      have hsup := P.sup_parts
      rw [hsingle, sup_singleton, id_eq, sdiff_empty] at hsup
      exact (ne_of_lt he') (congrArg Finset.card hsup)
    omega
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr hD0)
    omega

theorem vertex_order {J D : Finset L} (hD : D ⊆ J)
    (P : Finpartition (J \ D)) : D.card + P.parts.card ≤ J.card := by
  have := P.card_parts_le_card
  rw [card_sdiff_of_subset hD] at this
  have := card_le_card hD
  omega

/-- Sum over components independently at each outgoing edge. -/
theorem sum_components {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] (d : ℕ)
    (A : (I → S) → ℝ) (R : I → S → ℝ) :
    (∑ C : I → S × Fin d, A (fun i => (C i).1) * ∏ i, R i (C i).1) =
      ∑ site : I → S, A site * ∏ i, (d : ℝ) * R i (site i) := by
  classical
  calc
    _ = ∑ p : (I → S) × (I → Fin d), A p.1 * ∏ i, R i (p.1 i) :=
      Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => S) (fun _ => Fin d))
        _ _ (fun _ => rfl)
    _ = _ := ?_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro site _
  change (∑ _ : I → Fin d, A site * ∏ i, R i (site i)) = _
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    prod_mul_distrib, prod_const, card_univ]
  ring

end

end SigmaModel.EuclidRecursion
