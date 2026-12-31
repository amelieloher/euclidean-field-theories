module

public import Phi44Eps.Defs.S6.Colourings
public import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.Lower.Regroup
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Regroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring

/-!
# Four currents in two groups

Sums over the colourings of a current with four colours, where the colours are in two groups of two.

* `hasSum_groups`: the sum over all currents `k` of `J^k/k!` times a sum over the colourings of `k` is a product of two sums over pairs of currents.
* `count_meet`: at a fixed current, the switching lemma in both groups (paper, line 1341). The edges of the colours `0`, …, `3` have the sources `{x_i, w}` in the first
  count; in the second one the sources `{x₀,x₁}`, `∅`, `{x₂,x₃}`, `∅`, and `w` is in the cluster of `x₀` in the first group and in that of `x₂` in the second group.
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs.SignsLower

open _root_.Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A family of four currents as two pairs, in the order `σ`. -/
private def groupEquiv (V : Type) (σ : Equiv.Perm (Fin 4)) : (Fin 4 → Current V) ≃ (Current V × Current V) × (Current V × Current V) where
  toFun q := ((q (σ 0), q (σ 1)), (q (σ 2), q (σ 3)))
  invFun p r := ![p.1.1, p.1.2, p.2.1, p.2.2] (σ.symm r)
  left_inv q := by
    funext r
    obtain ⟨i, rfl⟩ := σ.surjective r
    simp only [Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  right_inv p := by simp

private theorem hasSum_families {J : Matrix V V ℝ} (hJ : J.IsSymm) (σ : Equiv.Perm (Fin 4)) (A B A' B' : Finset V)
    {F F' : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C) (hF' : ∃ C, ∀ k k', |F' k k'| ≤ C) :
    HasSum (fun q : Fin 4 → Current V => (∏ r, (q r).weight J) *
      if (q (σ 0)).sources = A ∧ (q (σ 1)).sources = B ∧ (q (σ 2)).sources = A' ∧ (q (σ 3)).sources = B'
        then F (q (σ 0)) (q (σ 1)) * F' (q (σ 2)) (q (σ 3)) else 0) (pairSum J A B F * pairSum J A' B' F') := by
  have h₁ := summable_pairTerm hJ A B hF
  have h₂ := summable_pairTerm hJ A' B' hF'
  have h := h₁.hasSum.mul h₂.hasSum (summable_mul_of_summable_norm h₁.norm h₂.norm)
  rw [← (groupEquiv V σ).hasSum_iff] at h
  refine h.congr_fun fun q => ?_
  have hw : ∏ r, (q r).weight J = (q (σ 0)).weight J * (q (σ 1)).weight J * ((q (σ 2)).weight J * (q (σ 3)).weight J) := by
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four]
    ring
  rw [hw]
  simp only [Function.comp_apply, groupEquiv, Equiv.coe_fn_mk, pairTerm]
  by_cases ha : (q (σ 0)).sources = A ∧ (q (σ 1)).sources = B
  · by_cases hb : (q (σ 2)).sources = A' ∧ (q (σ 3)).sources = B'
    · rw [ite_eq_left ⟨ha.1, ha.2, hb⟩, ite_eq_left ha, ite_eq_left hb]
      ring
    · rw [ite_eq_right fun h => hb h.2.2, ite_eq_right hb, mul_zero, mul_zero]
  · rw [ite_eq_right fun h => ha ⟨h.1, h.2.1⟩, ite_eq_right ha, mul_zero, zero_mul]

/-- **Sums over colourings with two independent groups of colours**, for any order `σ` of the colours. -/
theorem hasSum_groups {J : Matrix V V ℝ} (hJ : J.IsSymm) (σ : Equiv.Perm (Fin 4)) (A B A' B' : Finset V)
    {F F' : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C) (hF' : ∃ C, ∀ k k', |F' k k'| ≤ C) :
    HasSum (fun k : Current V => k.weight J * ∑ c : Colouring k (Fin 4),
      if (c.current (σ 0)).sources = A ∧ (c.current (σ 1)).sources = B ∧ (c.current (σ 2)).sources = A' ∧ (c.current (σ 3)).sources = B'
        then F (c.current (σ 0)) (c.current (σ 1)) * F' (c.current (σ 2)) (c.current (σ 3)) else 0)
      (pairSum J A B F * pairSum J A' B' F') :=
  hasSum_colourings J (fun q => if (q (σ 0)).sources = A ∧ (q (σ 1)).sources = B ∧ (q (σ 2)).sources = A' ∧ (q (σ 3)).sources = B'
    then F (q (σ 0)) (q (σ 1)) * F' (q (σ 2)) (q (σ 3)) else 0) (hasSum_families hJ σ A B A' B' hF hF')

/-! ### The switching lemma at a fixed current -/

private theorem bounded_at {φ : Current V → ℝ} (hφ : ∀ m, |φ m| ≤ 1) (m : Current V) :
    ∃ C, ∀ k k' : Current V, |if k + k' = m then φ (k + k') else 0| ≤ C :=
  ⟨1, fun k k' => by split_ifs <;> simp [hφ]⟩

/-- At a fixed current the sum over the colourings is a finite sum of products. -/
private theorem weight_mul_groups {J : Matrix V V ℝ} (hJ : J.IsSymm) (k : Current V) (A B A' B' : Finset V) {φ ψ : Current V → ℝ}
    (hφ : ∀ m, |φ m| ≤ 1) (hψ : ∀ m, |ψ m| ≤ 1) :
    k.weight J * (∑ c : Colouring k (Fin 4),
      if (c.current 0).sources = A ∧ (c.current 1).sources = B ∧ (c.current 2).sources = A' ∧ (c.current 3).sources = B'
        then φ (c.current 0 + c.current 1) * ψ (c.current 2 + c.current 3) else 0) =
      ∑ m ∈ Iic k, pairSum J A B (fun l l' => if l + l' = m then φ (l + l') else 0) *
        pairSum J A' B' (fun l l' => if l + l' = k - m then ψ (l + l') else 0) := by
  have h₁ := weight_mul_sum J k (κ := Fin 4) fun q =>
    if (q 0).sources = A ∧ (q 1).sources = B ∧ (q 2).sources = A' ∧ (q 3).sources = B' then φ (q 0 + q 1) * ψ (q 2 + q 3) else 0
  have h₂ := hasSum_sum (s := Iic k) fun m _ => hasSum_families hJ (Equiv.refl _) A B A' B' (bounded_at hφ m) (bounded_at hψ (k - m))
  refine h₁.unique (h₂.congr_fun fun q => ?_)
  simp only [Equiv.refl_apply]
  rw [← mul_sum]
  have hs : ∑ r, q r = (q 0 + q 1) + (q 2 + q 3) := by rw [Fin.sum_univ_four, add_assoc (q 0 + q 1)]
  rw [hs]
  by_cases hk : (q 0 + q 1) + (q 2 + q 3) = k
  · rw [ite_eq_left hk]
    congr 1
    have hmem : q 0 + q 1 ∈ Iic k := mem_Iic.2 fun e => by rw [← hk]; exact Nat.le_add_right _ _
    have hsub : q 2 + q 3 = k - (q 0 + q 1) := by
      rw [← hk]
      exact funext fun e => (Nat.add_sub_cancel_left _ _).symm
    rw [sum_eq_single_of_mem _ hmem fun m _ hm => by simp [hm.symm]]
    simp only [ite_true, ← hsub]
  · rw [ite_eq_right hk, sum_eq_zero, mul_zero]
    intro m hm
    have h0 : ¬ (q 0 + q 1 = m ∧ q 2 + q 3 = k - m) := fun h => hk (by rw [h.1, h.2]; exact add_sub_current (mem_Iic.1 hm))
    by_cases h1 : q 0 + q 1 = m
    · have h2 : ¬ q 2 + q 3 = k - m := fun h => h0 ⟨h1, h⟩
      simp [h2]
    · simp [h1]

private theorem abs_ind_le (P : Prop) [Decidable P] : |if P then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> simp

/-- The switching lemma in one group: the sources of the second current move to the first one (paper, line 1341). -/
private theorem pairSum_meet {J : Matrix V V ℝ} (hJ : J.IsSymm) (u v w : V) (m : Current V) :
    pairSum J (oddSites ![u, v]) ∅ (fun k k' => if k + k' = m then (if w ∈ (k + k').cluster u then 1 else 0) else 0) =
      pairSum J (oddSites ![u, w]) (oddSites ![v, w]) fun k k' => if k + k' = m then 1 else 0 := by
  rw [pairSum_switch hJ _ _ (oddSites ![v, w]) (F := fun m' => if m' = m then (if w ∈ m'.cluster u then 1 else 0) else 0)
      ⟨1, fun m' => by split_ifs <;> simp⟩ fun m' hm h0 => ?_, oddSites_symmDiff_cancel, ← bot_eq_empty, bot_symmDiff]
  · refine pairSum_congr J fun k k' hk _ => ?_
    rw [ite_eq_left (mem_cluster_add_left (mem_cluster_of_sources hk))]
  · rw [← bot_eq_empty, symmDiff_bot] at hm
    have hw : w ∈ m'.cluster u := by
      by_contra hw
      exact h0 (by simp [hw])
    exact evenOnClusters_pair (mem_cluster_trans (mem_cluster_comm.1 (mem_cluster_of_sources hm)) hw)

/-- The matrix with all entries one: for it every current has a positive weight. -/
private def ones (V : Type) : Matrix V V ℝ := fun _ _ => 1

omit [Fintype V] [DecidableEq V] in
private theorem ones_symm : (ones V).IsSymm := by
  ext a b
  rfl

private theorem weight_ones_pos (k : Current V) : 0 < k.weight (ones V) := by
  refine prod_pos fun ⟨e, he⟩ _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [bondCoupling_mk ones_symm he]
    exact div_pos (pow_pos zero_lt_one _) (Nat.cast_pos.2 (Nat.factorial_pos _))

/-- **The switching lemma in both groups of colours**, at a fixed current `k` (paper, line 1341). -/
theorem count_meet (k : Current V) (x : Fin 4 → V) (w : V) :
    (∑ c : Colouring k (Fin 4), if (c.current 0).sources = oddSites ![x 0, w] ∧ (c.current 1).sources = oddSites ![x 1, w] ∧
        (c.current 2).sources = oddSites ![x 2, w] ∧ (c.current 3).sources = oddSites ![x 3, w] then (1 : ℝ) else 0) =
      ∑ c : Colouring k (Fin 4), if (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 1).sources = ∅ ∧
        (c.current 2).sources = oddSites ![x 2, x 3] ∧ (c.current 3).sources = ∅
          then (if w ∈ (c.current 0 + c.current 1).cluster (x 0) then 1 else 0) * (if w ∈ (c.current 2 + c.current 3).cluster (x 2) then 1 else 0)
          else 0 := by
  have hJ : (ones V).IsSymm := ones_symm
  refine mul_left_cancel₀ (weight_ones_pos k).ne' ?_
  have h₁ := weight_mul_groups hJ k (oddSites ![x 0, w]) (oddSites ![x 1, w]) (oddSites ![x 2, w]) (oddSites ![x 3, w])
    (φ := fun _ => 1) (ψ := fun _ => 1) (by simp) (by simp)
  have h₂ := weight_mul_groups hJ k (oddSites ![x 0, x 1]) ∅ (oddSites ![x 2, x 3]) ∅
    (φ := fun m => if w ∈ m.cluster (x 0) then 1 else 0) (ψ := fun m => if w ∈ m.cluster (x 2) then 1 else 0)
    (fun _ => abs_ind_le _) (fun _ => abs_ind_le _)
  simp only [mul_one] at h₁
  rw [h₁, h₂]
  exact sum_congr rfl fun m _ => by rw [pairSum_meet hJ, pairSum_meet hJ]

end Phi44Eps.Proofs.SignsLower
