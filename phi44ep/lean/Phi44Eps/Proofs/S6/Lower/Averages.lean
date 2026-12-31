module

public import Phi44Eps.Defs.Core.Cumulant
public import Phi44Eps.Defs.S6.Signs
public import Phi44Eps.Proofs.S6.Lower.Pointwise
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Phi44Eps.Proofs.S6.Lower.Families
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Proof
import Phi44Eps.Proofs.S6.TwoCurrents.Sums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The averages of the counts (paper, lines 1337–1355)

At fixed sites `x₀, …, x₃`, the sum over `k` of `J^k/k!` times `ell`, `star` and `moment`. Divided by `𝒵⁴`, they are

* `hasSum_ell`: `∑_w ∏ᵢ G(xᵢ,w)`;
* `hasSum_star`: `V₂(x₀,…,x₃)/2`, by (e.bubble.four) and the switching lemma;
* `hasSum_moment`: `∑_{w,w'} [1_{w,w'∈𝒞}]_{x₀x₁} [1_{w,w'∈𝒞}]_{x₂x₃}`, since the two groups of colours are independent.
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs.SignsLower

open _root_.Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- `[1_{w,w'∈𝒞}]_{uv}`, the left side of (e.bubble.two). -/
noncomputable def meetBracket (J : Matrix V V ℝ) (u v w w' : V) : ℝ :=
  currentBracket J u v fun k k' => if w ∈ (k + k').cluster u ∧ w' ∈ (k + k').cluster u then 1 else 0

theorem partition_pos (hJ : IsFerromagnetic J) : 0 < currentPartition J := currentPartition_pos hJ.1

theorem meetBracket_nonneg (hJ : IsFerromagnetic J) (u v w w' : V) : 0 ≤ meetBracket J u v w w' := by
  refine mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun p => ?_)
  unfold bracketTerm
  have h₁ := weight_nonneg hJ p.1
  have h₂ := weight_nonneg hJ p.2
  split_ifs <;> positivity

/-- (e.bubble.two) -/
theorem meetBracket_le (hJ : IsFerromagnetic J) (u v w w' : V) :
    meetBracket J u v w w' ≤
      signTwoPoint J w w' * (signTwoPoint J u w * signTwoPoint J w' v + signTwoPoint J u w' * signTwoPoint J w v) := by
  have h := (((twoCurrents V J hJ).2 u v).2.2 w w').2.2
  unfold meetBracket
  convert h

/-- The groups `{0,1}` and `{2,3}` of colours. -/
private theorem hasSum_groups_one (hJ : J.IsSymm) (A B A' B' : Finset V)
    {F F' : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C) (hF' : ∃ C, ∀ k k', |F' k k'| ≤ C) :
    HasSum (fun k : Current V => k.weight J * ∑ c : Colouring k (Fin 4),
      if (c.current 0).sources = A ∧ (c.current 1).sources = B ∧ (c.current 2).sources = A' ∧ (c.current 3).sources = B'
        then F (c.current 0) (c.current 1) * F' (c.current 2) (c.current 3) else 0) (pairSum J A B F * pairSum J A' B' F') :=
  hasSum_groups hJ (Equiv.refl _) A B A' B' hF hF'

/-- The groups `{0,2}` and `{1,3}` of colours. -/
private theorem hasSum_groups_two (hJ : J.IsSymm) (A B A' B' : Finset V)
    {F F' : Current V → Current V → ℝ} (hF : ∃ C, ∀ k k', |F k k'| ≤ C) (hF' : ∃ C, ∀ k k', |F' k k'| ≤ C) :
    HasSum (fun k : Current V => k.weight J * ∑ c : Colouring k (Fin 4),
      if (c.current 0).sources = A ∧ (c.current 2).sources = B ∧ (c.current 1).sources = A' ∧ (c.current 3).sources = B'
        then F (c.current 0) (c.current 2) * F' (c.current 1) (c.current 3) else 0) (pairSum J A B F * pairSum J A' B' F') :=
  hasSum_groups hJ (Equiv.swap 1 2) A B A' B' hF hF'

private theorem currentSum_pair (hJ : J.IsSymm) (u v : V) : currentSum J (oddSites ![u, v]) = currentPartition J * signTwoPoint J u v := by
  rw [signTwoPoint_eq hJ, mul_div_cancel₀ _ (currentPartition_pos hJ).ne']

/-- Line 1338. -/
theorem hasSum_ell (hJ : IsFerromagnetic J) (x : Fin 4 → V) :
    HasSum (fun k : Current V => k.weight J * ell k x)
      (currentPartition J ^ 4 * ∑ w, signTwoPoint J (x 0) w * signTwoPoint J (x 1) w * (signTwoPoint J (x 2) w * signTwoPoint J (x 3) w)) := by
  have h := hasSum_sum (s := (univ : Finset V)) fun w _ => hasSum_groups_one hJ.1 (oddSites ![x 0, w]) (oddSites ![x 1, w])
    (oddSites ![x 2, w]) (oddSites ![x 3, w]) (F := fun _ _ => 1) (F' := fun _ _ => 1) ⟨1, by simp⟩ ⟨1, by simp⟩
  have hv : ∑ w, pairSum J (oddSites ![x 0, w]) (oddSites ![x 1, w]) (fun _ _ => 1) *
      pairSum J (oddSites ![x 2, w]) (oddSites ![x 3, w]) (fun _ _ => 1) = currentPartition J ^ 4 *
        ∑ w, signTwoPoint J (x 0) w * signTwoPoint J (x 1) w * (signTwoPoint J (x 2) w * signTwoPoint J (x 3) w) := by
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [pairSum_const hJ.1, pairSum_const hJ.1, currentSum_pair hJ.1, currentSum_pair hJ.1, currentSum_pair hJ.1, currentSum_pair hJ.1]
    ring
  rw [hv] at h
  refine h.congr_fun fun k => ?_
  rw [ell, mul_sum]
  exact sum_congr rfl fun w _ => congrArg _ (sum_congr rfl fun c _ => by rw [mul_one])

/-- The number `t` of line 1232 is `𝒵² V₂/2`. -/
private theorem pairSum_joined (hJ : IsFerromagnetic J) (u v w w' : V) :
    pairSum J (oddSites ![u, v]) (oddSites ![w, w'])
      (fun k k' => if v ∈ (k + k').cluster u ∧ w ∈ (k + k').cluster u ∧ w' ∈ (k + k').cluster u then 1 else 0) =
      currentPartition J ^ 2 * (signedCumulant (signLaw J) ![u, v, w, w'] / 2) := by
  have h := pairSum_switch hJ.1 (oddSites ![u, v]) (oddSites ![w, w']) (oddSites ![w, w'])
    (F := fun m => if v ∈ m.cluster u ∧ w ∈ m.cluster u ∧ w' ∈ m.cluster u then 1 else 0)
    ⟨1, fun m => by split_ifs <;> simp⟩
    fun m _ h0 => evenOnClusters_pair (mem_cluster_trans (mem_cluster_comm.1 (mem_of_ite_ne h0).2.1) (mem_of_ite_ne h0).2.2)
  rw [oddSites_symmDiff, symmDiff_self, bot_eq_empty] at h
  have h' := sum_one_cluster hJ.1 u v w w'
  have hV := (((twoCurrents V J hJ).2 u v).2.2 w w').2.1
  rw [currentBracket_eq, pairSum_sub hJ.1 _ _ ⟨_, fun _ _ => le_rfl⟩ (bounded_off J u w w'), pairSum_const hJ.1, ← currentPartition_eq] at hV
  rw [h]
  have hZ := (currentPartition_pos hJ.1).ne'
  refine Eq.trans ?_ (h'.trans ?_)
  · refine pairSum_congr J fun k k' _ _ => ?_
    congr 1
  · rw [hV, currentSum_pair hJ.1, currentSum_pair hJ.1]
    field_simp

/-- Line 1351. -/
theorem hasSum_star (hJ : IsFerromagnetic J) (x : Fin 4 → V) :
    HasSum (fun k : Current V => k.weight J * star k x)
      (currentPartition J ^ 4 * (signedCumulant (signLaw J) ![x 0, x 1, x 2, x 3] / 2)) := by
  have h := hasSum_groups_two hJ.1 (oddSites ![x 0, x 1]) (oddSites ![x 2, x 3]) ∅ ∅
    (F := fun k k' => if x 1 ∈ (k + k').cluster (x 0) ∧ x 2 ∈ (k + k').cluster (x 0) ∧ x 3 ∈ (k + k').cluster (x 0) then 1 else 0)
    (F' := fun _ _ => 1) (bounded_ite₂ fun m => x 1 ∈ m.cluster (x 0) ∧ x 2 ∈ m.cluster (x 0) ∧ x 3 ∈ m.cluster (x 0)) ⟨1, by simp⟩
  rw [pairSum_joined hJ, pairSum_const hJ.1, ← currentPartition_eq, one_mul, mul_right_comm, ← sq, ← pow_add] at h
  refine h.congr_fun fun k => ?_
  rw [star]
  exact congrArg _ (sum_congr rfl fun c _ => by rw [mul_one])

private theorem pairSum_meetBracket (hJ : J.IsSymm) (u v w w' : V) :
    pairSum J (oddSites ![u, v]) ∅ (fun k k' => if w ∈ (k + k').cluster u ∧ w' ∈ (k + k').cluster u then 1 else 0) =
      currentPartition J ^ 2 * meetBracket J u v w w' := by
  rw [meetBracket, currentBracket_eq, mul_inv_cancel_left₀ (pow_ne_zero 2 (currentPartition_pos hJ).ne')]

private theorem ind_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Line 1353. -/
theorem hasSum_moment (hJ : IsFerromagnetic J) (x : Fin 4 → V) :
    HasSum (fun k : Current V => k.weight J * moment k x)
      (currentPartition J ^ 4 * ∑ w, ∑ w', meetBracket J (x 0) (x 1) w w' * meetBracket J (x 2) (x 3) w w') := by
  have h := hasSum_sum (s := (univ : Finset V)) fun w _ => hasSum_sum (s := (univ : Finset V)) fun w' _ =>
    hasSum_groups_one hJ.1 (oddSites ![x 0, x 1]) ∅ (oddSites ![x 2, x 3]) ∅
      (bounded_ite₂ fun m => w ∈ m.cluster (x 0) ∧ w' ∈ m.cluster (x 0)) (bounded_ite₂ fun m => w ∈ m.cluster (x 2) ∧ w' ∈ m.cluster (x 2))
  have hv (w w' : V) : currentPartition J ^ 2 * meetBracket J (x 0) (x 1) w w' * (currentPartition J ^ 2 * meetBracket J (x 2) (x 3) w w') =
      currentPartition J ^ 4 * (meetBracket J (x 0) (x 1) w w' * meetBracket J (x 2) (x 3) w w') := by ring
  simp only [pairSum_meetBracket hJ.1, hv] at h
  simp only [mul_sum]
  refine h.congr_fun fun k => ?_
  simp only [← mul_sum]
  congr 1
  rw [moment, sum_congr rfl fun w _ => sum_comm, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 1).sources = ∅ ∧
      (c.current 2).sources = oddSites ![x 2, x 3] ∧ (c.current 3).sources = ∅
  · simp only [ite_eq_left hc]
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
    rw [← ind_mul, ← ind_mul]
    ring
  · simp only [ite_eq_right hc, sum_const_zero]

end Phi44Eps.Proofs.SignsLower
