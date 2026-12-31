module

public import Phi44Eps.Defs.S6.Signs
public import Phi44Eps.Statements.S5.Currents
import Phi44Eps.Proofs.S5.Signs.CurrentSum
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S6.Switching.SwitchingLemma
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Regroup
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sums over one and over two currents

`currentSum J A` is the sum of `J^k/k!` over the currents with the sources `A`, and `pairSum J A B F` the sum of `F(k,k')` over the pairs with the sources `A` and `B`.

* `ferroExpect_eq_currentSum`: moments of signs are quotients of sums over currents (e.ferro.current, line 774).
* `pairSum_switch`: the switching lemma (line 778), summed over all `k + k'` with a test function of `k + k'`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped symmDiff

namespace Phi44Eps.Proofs.TwoCurrents

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of `J^k/k!` over the currents with the sources `A`. -/
noncomputable def currentSum (J : Matrix V V ℝ) (A : Finset V) : ℝ := ∑' k : Current V, if k.sources = A then k.weight J else 0

/-- The term of a pair of currents with the sources `A` and `B`. -/
noncomputable def pairTerm (J : Matrix V V ℝ) (A B : Finset V) (F : Current V → Current V → ℝ) (p : Current V × Current V) : ℝ :=
  if p.1.sources = A ∧ p.2.sources = B then p.1.weight J * p.2.weight J * F p.1 p.2 else 0

/-- The sum of `J^k/k! J^{k'}/k'! F(k,k')` over the pairs of currents with the sources `A` and `B`. -/
noncomputable def pairSum (J : Matrix V V ℝ) (A B : Finset V) (F : Current V → Current V → ℝ) : ℝ := ∑' p, pairTerm J A B F p

theorem currentPartition_eq (J : Matrix V V ℝ) : currentPartition J = currentSum J ∅ := rfl

theorem currentBracket_eq (J : Matrix V V ℝ) (u v : V) (F : Current V → Current V → ℝ) :
    currentBracket J u v F = (currentPartition J ^ 2)⁻¹ * pairSum J (oddSites ![u, v]) ∅ F := rfl

theorem pairSum_congr (J : Matrix V V ℝ) {A B : Finset V} {F F' : Current V → Current V → ℝ}
    (h : ∀ k k', k.sources = A → k'.sources = B → F k k' = F' k k') : pairSum J A B F = pairSum J A B F' := by
  refine tsum_congr fun p => ?_
  unfold pairTerm
  split_ifs with hp
  · rw [h _ _ hp.1 hp.2]
  · rfl

end Definitions

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

theorem summable_abs_weight (hJ : J.IsSymm) : Summable fun k : Current V => |k.weight J| := (currentExpansion V J hJ).1

theorem summable_currentSum (hJ : J.IsSymm) (A : Finset V) : Summable fun k : Current V => if k.sources = A then k.weight J else 0 := by
  refine Summable.of_norm_bounded (summable_abs_weight hJ) fun k => ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact abs_nonneg _

theorem summable_pairTerm (hJ : J.IsSymm) (A B : Finset V) {F : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C) :
    Summable (pairTerm J A B F) := by
  obtain ⟨C, hC⟩ := hF
  have h := ((summable_abs_weight hJ).mul_of_nonneg (summable_abs_weight hJ) (fun _ => abs_nonneg _) fun _ => abs_nonneg _).mul_right C
  refine Summable.of_norm_bounded h fun p => ?_
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC p.1 p.2)
  unfold pairTerm
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _) (by positivity)
  · rw [norm_zero]; positivity

theorem pairSum_const (hJ : J.IsSymm) (A B : Finset V) (c : ℝ) :
    pairSum J A B (fun _ _ => c) = c * (currentSum J A * currentSum J B) := by
  rw [currentSum, currentSum, tsum_mul_tsum_of_summable_norm (summable_currentSum hJ A).norm (summable_currentSum hJ B).norm, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  unfold pairTerm
  by_cases h : p.1.sources = A <;> by_cases h' : p.2.sources = B <;> simp [h, h', mul_comm]

theorem pairSum_sub (hJ : J.IsSymm) (A B : Finset V) {F F' : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C)
    (hF' : ∃ C, ∀ k k', |F' k k'| ≤ C) : pairSum J A B (fun k k' => F k k' - F' k k') = pairSum J A B F - pairSum J A B F' := by
  rw [pairSum, pairSum, pairSum, ← (summable_pairTerm hJ A B hF).tsum_sub (summable_pairTerm hJ A B hF')]
  refine tsum_congr fun p => ?_
  unfold pairTerm
  split_ifs <;> ring

theorem pairSum_add (hJ : J.IsSymm) (A B : Finset V) {F F' : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C)
    (hF' : ∃ C, ∀ k k', |F' k k'| ≤ C) : pairSum J A B (fun k k' => F k k' + F' k k') = pairSum J A B F + pairSum J A B F' := by
  rw [pairSum, pairSum, pairSum, ← (summable_pairTerm hJ A B hF).tsum_add (summable_pairTerm hJ A B hF')]
  refine tsum_congr fun p => ?_
  unfold pairTerm
  split_ifs <;> ring

theorem pairSum_mul_left (J : Matrix V V ℝ) (A B : Finset V) (c : ℝ) (F : Current V → Current V → ℝ) :
    pairSum J A B (fun k k' => c * F k k') = c * pairSum J A B F := by
  rw [pairSum, pairSum, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  unfold pairTerm
  split_ifs <;> ring

theorem weight_nonneg (hJ : IsFerromagnetic J) (k : Current V) : 0 ≤ k.weight J := by
  refine prod_nonneg fun ⟨e, he⟩ _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [bondCoupling_mk hJ.1]
    have := hJ.2 a b fun h => he (Sym2.mk_isDiag_iff.2 h)
    positivity

theorem pairSum_mono (hJ : IsFerromagnetic J) (A B : Finset V) {F F' : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C)
    (hF' : ∃ C, ∀ k k', |F' k k'| ≤ C) (h : ∀ k k', F k k' ≤ F' k k') : pairSum J A B F ≤ pairSum J A B F' := by
  refine (summable_pairTerm hJ.1 A B hF).tsum_le_tsum (fun p => ?_) (summable_pairTerm hJ.1 A B hF')
  unfold pairTerm
  split_ifs
  · exact mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg (weight_nonneg hJ _) (weight_nonneg hJ _))
  · exact le_rfl

/-- The order of the two currents does not matter. -/
theorem pairSum_swap (J : Matrix V V ℝ) (A B : Finset V) (F : Current V → Current V → ℝ) :
    pairSum J A B F = pairSum J B A fun k k' => F k' k := by
  rw [pairSum, pairSum, ← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [pairTerm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, and_comm, mul_comm (p.2.weight J)]

/-- A sum over pairs as an iterated sum. -/
theorem pairSum_eq_tsum_tsum (hJ : J.IsSymm) (A B : Finset V) {F : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C) :
    pairSum J A B F =
      ∑' k : Current V, (if k.sources = A then k.weight J else 0) * ∑' k' : Current V, if k'.sources = B then k'.weight J * F k k' else 0 := by
  rw [pairSum, (summable_pairTerm hJ A B hF).tsum_prod]
  refine tsum_congr fun k => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k' => ?_
  unfold pairTerm
  by_cases h : k.sources = A <;> by_cases h' : k'.sources = B <;> simp [h, h', mul_assoc]

private theorem pairSum_eq_sum (hJ : J.IsSymm) (A B : Finset V) {F : Current V → ℝ} (hF : ∃ C, ∀ m, |F m| ≤ C) :
    pairSum J A B (fun k k' => F (k + k')) =
      ∑' m : Current V, F m * ∑ k ∈ Iic m, if k.sources = A ∧ (m - k).sources = B then k.weight J * (m - k).weight J else 0 := by
  obtain ⟨C, hC⟩ := hF
  have hs := summable_pairTerm hJ A B (F := fun k k' => F (k + k')) ⟨C, fun k k' => hC (k + k')⟩
  rw [pairSum, tsum_pairs_eq hs]
  refine tsum_congr fun m => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [pairTerm]
  dsimp only
  rw [add_sub_current (mem_Iic.1 hk)]
  split_ifs <;> ring

/-- **The switching lemma, summed over all pairs**, with a test function of `k + k'` that vanishes unless every cluster contains an even number of the sites in `S`. -/
theorem pairSum_switch (hJ : J.IsSymm) (A B S : Finset V) {F : Current V → ℝ} (hF : ∃ C, ∀ m, |F m| ≤ C)
    (hS : ∀ m : Current V, m.sources = A ∆ B → F m ≠ 0 → m.EvenOnClusters S) :
    pairSum J A B (fun k k' => F (k + k')) = pairSum J (A ∆ S) (B ∆ S) fun k k' => F (k + k') := by
  rw [pairSum_eq_sum hJ A B hF, pairSum_eq_sum hJ _ _ hF]
  refine tsum_congr fun m => ?_
  by_cases h0 : F m = 0
  · rw [h0, zero_mul, zero_mul]
  by_cases hm : m.sources = A ∆ B
  · rw [switchingLemma V J hJ m A B S (hS m hm h0)]
  have hz (A' B' : Finset V) (h : A' ∆ B' = A ∆ B) :
      (∑ k ∈ Iic m, if k.sources = A' ∧ (m - k).sources = B' then k.weight J * (m - k).weight J else 0) = 0 := by
    refine sum_eq_zero fun k hk => ite_eq_right fun hc => hm ?_
    rw [← h, ← hc.1, ← hc.2, ← sources_add, add_sub_current (mem_Iic.1 hk)]
  rw [hz A B rfl, hz (A ∆ S) (B ∆ S) (by rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot])]

private theorem oddSites_empty (x : Fin 0 → V) : oddSites x = ∅ := by
  ext v
  simp [oddSites]

private theorem partition_pos (J : Matrix V V ℝ) : 0 < (ferroPartition ⊤ 1 J 0).toReal := by
  rw [Signs.ferroPartition_top_toReal]
  exact Signs.sum_signWeight_pos _ _ _

private theorem partition_eq (hJ : J.IsSymm) :
    (ferroPartition ⊤ 1 J 0).toReal = Real.exp ((∑ v, J v v) / 2) * 2 ^ Fintype.card V * currentPartition J := by
  have h := (currentExpansion V J hJ).2 (Fin 0) Fin.elim0
  have := Signs.isProbabilityMeasure_ferroLaw_top 1 J 0
  have h1 : ferroExpect ⊤ 1 J 0 (fun _ => (1 : ℝ)) = 1 := by
    rw [ferroExpect, integral_const, probReal_univ, one_smul]
  simp only [univ_eq_empty, prod_empty, h1, mul_one, oddSites_empty] at h
  exact h

theorem currentPartition_pos (hJ : J.IsSymm) : 0 < currentPartition J := by
  have h := partition_pos J
  rw [partition_eq hJ] at h
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h

/-- **Moments of signs** as quotients of sums over currents. -/
theorem ferroExpect_eq_currentSum (hJ : J.IsSymm) {ι : Type} [Fintype ι] (x : ι → V) :
    ferroExpect ⊤ 1 J 0 (fun σ => ∏ i, σ (x i)) = currentSum J (oddSites x) / currentPartition J := by
  have h := (currentExpansion V J hJ).2 ι x
  rw [partition_eq hJ, mul_assoc] at h
  rw [eq_div_iff (currentPartition_pos hJ).ne', mul_comm]
  exact mul_left_cancel₀ (by positivity) h

theorem signTwoPoint_eq (hJ : J.IsSymm) (u v : V) : signTwoPoint J u v = currentSum J (oddSites ![u, v]) / currentPartition J := by
  rw [← ferroExpect_eq_currentSum hJ]
  simp only [Fin.prod_univ_two, signTwoPoint, ferroTwoPoint, Matrix.cons_val_zero, Matrix.cons_val_one]

end Phi44Eps.Proofs.TwoCurrents
