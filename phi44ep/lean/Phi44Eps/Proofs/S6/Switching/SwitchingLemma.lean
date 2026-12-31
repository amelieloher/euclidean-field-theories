module

public import Phi44Eps.Statements.S5.Currents
public import Phi44Eps.Defs.S6.Colourings
import Phi44Eps.Proofs.S6.Switching.Boundary
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp

/-!
# The switching lemma (paper, line 778)

A sum over the pairs of currents with the sum `m`, with the weights `J^k/k!`, is `J^m/m!` times a sum over the colourings of the edges of `m` with two colours
(`sum_weight_mul_weight`). A set of edges with the boundary `S` changes its colour. This is a bijection of the colourings, and it adds `S` to the sources of both colours.
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem current_one_eq {m : Current V} (c : Colouring m (Fin 2)) : c.current 1 = m - c.current 0 := by
  funext e
  have h := c.sum_current e
  rw [Fin.sum_univ_two] at h
  rw [Pi.sub_apply]
  omega

private theorem card_colour_zero (N j : ℕ) : #{a : Fin N → Fin 2 | #{i | a i = 0} = j} = N.choose j := by
  have h : #(powersetCard j (univ : Finset (Fin N))) = N.choose j := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← h]
  refine card_bij' (fun a _ => ({i | a i = 0} : Finset (Fin N))) (fun s _ i => if i ∈ s then 0 else 1) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ha).2⟩
  · intro s hs
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← (mem_powersetCard.mp hs).2]
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  · intro a _
    funext i
    by_cases hi : a i = 0
    · simp [hi]
    · simp only [mem_filter, mem_univ, true_and, hi, ite_false]
      omega
  · intro s _
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

private theorem card_current_zero (m k : Current V) :
    #{c : Colouring m (Fin 2) | c.current 0 = k} = ∏ e, (m e).choose (k e) := by
  have h : ({c : Colouring m (Fin 2) | c.current 0 = k} : Finset _) =
      Fintype.piFinset fun e => ({a : Fin (m e) → Fin 2 | #{i | a i = 0} = k e} : Finset _) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, Colouring.current]
  rw [h, Fintype.card_piFinset]
  exact prod_congr rfl fun e _ => card_colour_zero _ _

private theorem weight_mul_weight (J : Matrix V V ℝ) {m k : Current V} (h : k ≤ m) :
    k.weight J * (m - k).weight J = m.weight J * ∏ e, ((m e).choose (k e) : ℝ) := by
  simp only [Current.weight, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have he : k e ≤ m e := h e
  rw [Pi.sub_apply, Nat.cast_choose ℝ he, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' he]
  have h₁ : ((m e).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- **Pairs of currents and colourings with two colours.** The sum over the pairs `(k, m - k)` with the weights `J^k/k!` is `J^m/m!` times the sum over the colourings of
the edges of `m` with two colours, where `k` are the edges of the colour `0` and `m - k` those of the colour `1`. -/
theorem sum_weight_mul_weight (J : Matrix V V ℝ) (m : Current V) (F : Current V → Current V → ℝ) :
    ∑ k ∈ Iic m, k.weight J * (m - k).weight J * F k (m - k) =
      m.weight J * ∑ c : Colouring m (Fin 2), F (c.current 0) (c.current 1) := by
  have hmaps : ∀ c ∈ (univ : Finset (Colouring m (Fin 2))), c.current 0 ∈ Iic m := fun c _ => by
    rw [mem_Iic]
    intro e
    have h := c.sum_current e
    rw [Fin.sum_univ_two] at h
    exact (Nat.le_add_right _ _).trans_eq h
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hF : ∀ c ∈ ({c : Colouring m (Fin 2) | c.current 0 = k} : Finset _), F (c.current 0) (c.current 1) = F k (m - k) := fun c hc => by
    rw [current_one_eq, (mem_filter.mp hc).2]
  rw [sum_congr rfl hF, sum_const, card_current_zero, nsmul_eq_mul, Nat.cast_prod, weight_mul_weight J (mem_Iic.mp hk), mul_assoc]

/-- **The switching lemma** (line 778). -/
theorem switchingLemma : SwitchingLemma.Stmt := by
  intro V _ _ J _ m A B S hS
  obtain ⟨T, hT⟩ := exists_boundary_of_evenOnClusters S hS
  have key (A B : Finset V) : (∑ k ∈ Iic m, if k.sources = A ∧ (m - k).sources = B then k.weight J * (m - k).weight J else 0) =
      m.weight J * ∑ c : Colouring m (Fin 2), if (c.current 0).sources = A ∧ (c.current 1).sources = B then 1 else 0 := by
    rw [← sum_weight_mul_weight J m fun k k' => if k.sources = A ∧ k'.sources = B then 1 else 0]
    exact sum_congr rfl fun k _ => by rw [mul_ite, mul_one, mul_zero]
  rw [key, key]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight T) _ _ fun c => ?_
  rw [Equiv.coe_addRight, sources_current_add, sources_current_add, hT]
  simp only [symmDiff_left_inj]

end Phi44Eps.Proofs
