module

public import Phi44.Proofs.S7.Capacity.BlockGeometry
import Phi44.Proofs.S7.Capacity.Cutoff
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A partition of unity subordinate to the capacity plateaux

Paper line 1165. Normalize cutoffs of the distance to the block
whose support lies in the region on which the capacity cutoff is one.
-/

open Matrix Finset

namespace Phi44.Proofs

private noncomputable def capacityNarrowCutoff {b N : ℕ} (y : TorusSite N)
    (x : TorusSite (b * N)) : ℝ :=
  max 0 (1 - 4 * distToBlock b y x / b)

private theorem capacity_max_zero_lip (p q : ℝ) :
    |max 0 p - max 0 q| ≤ |p - q| := by
  rcases le_total p 0 with hp | hp <;> rcases le_total q 0 with hq | hq
  · simp [max_eq_left hp, max_eq_left hq]
  · rw [max_eq_left hp, max_eq_right hq, zero_sub, abs_neg, abs_of_nonneg hq, abs_of_nonpos (by linarith only [hp, hq])]
    linarith only [hp]
  · rw [max_eq_right hp, max_eq_left hq, sub_zero, abs_of_nonneg hp, abs_of_nonneg (by linarith only [hp, hq])]
    linarith only [hq]
  · rw [max_eq_right hp, max_eq_right hq]

private theorem capacity_narrow_lip {b N : ℕ} [NeZero b] [NeZero N] (y : TorusSite N)
    (x x' : TorusSite (b * N)) :
    |capacityNarrowCutoff (b := b) y x - capacityNarrowCutoff y x'| ≤ 4 * torusDist x x' / b := by
  obtain ⟨z, hz, he, hle⟩ := capacity_distToBlock_min y x
  obtain ⟨z', hz', he', hle'⟩ := capacity_distToBlock_min y x'
  have h : |distToBlock b y x - distToBlock b y x'| ≤ torusDist x x' := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith only [hle z' hz', he', coercive_dist_triangle x x' z'],
      by linarith only [hle' z hz, he, coercive_dist_triangle x' x z, coercive_dist_comm x' x]⟩
  have hh : (1 - 4 * distToBlock b y x / (b : ℝ)) - (1 - 4 * distToBlock b y x' / b) =
      -(4 * (distToBlock b y x - distToBlock b y x') / b) := by ring
  exact (capacity_max_zero_lip _ _).trans (by
    rw [hh, abs_neg, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (Nat.cast_nonneg b))

private theorem capacity_narrow_plateau {b N : ℕ} [NeZero b] [NeZero N] (y : TorusSite N)
    (x : TorusSite (b * N)) (h : capacityNarrowCutoff (b := b) y x ≠ 0) :
    blockCutoff b y x = 1 := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hh : 0 < 1 - 4 * distToBlock b y x / (b : ℝ) := by
    by_contra! h'
    exact h (max_eq_left h')
  have := (div_lt_iff₀ hb).mp (sub_pos.mp hh)
  exact capacity_cutoff_one y x (by linarith only [this])

/-- The nonnegative partition sums to one, is supported on the
plateaux, and is Lipschitz at the fine block scale. -/
public theorem capacity_partition_unity_of (hT : GaussianReference.planeWave.Stmt) :
    ∃ L > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], Odd b →
    ∃ π : TorusSite N → TorusField (b * N),
      (∀ x, ∑ y, π y x = 1) ∧ (∀ y x, 0 ≤ π y x ∧ π y x ≤ 1) ∧
      (∀ y x, π y x ≠ 0 → blockCutoff b y x = 1) ∧
      ∀ y x x', |π y x - π y x'| ≤ L * torusDist x x' / b := by
  obtain ⟨C, hC, hC'⟩ := capacity_cutoff_overlap
  refine ⟨4 + 8 * C, by positivity, ?_⟩
  intro b N _ _ hb
  classical
  let c := capacityNarrowCutoff (b := b) (N := N)
  let S (x : TorusSite (b * N)) := ∑ y, c y x
  let π (y : TorusSite N) (x : TorusSite (b * N)) := c y x / S x
  have hc₀ (y x) : 0 ≤ c y x := le_max_left _ _
  have hc₁ (y : TorusSite N) (x : TorusSite (b * N)) : c y x ≤ 1 := by
    obtain ⟨z, _, he, _⟩ := capacity_distToBlock_min y x
    have h := div_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (coercive_dist_nonneg x z))
      (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    change max 0 (1 - 4 * distToBlock b y x / b) ≤ 1
    rw [he]
    exact max_le (by norm_num) (by linarith only [h])
  have hS (x : TorusSite (b * N)) : 1 ≤ S x := by
    let y := capacityBlockIndex hT hb x
    have hy := capacityBlockIndex_mem hT hb x
    obtain ⟨z, _, he, hle⟩ := capacity_distToBlock_min y x
    have hh := hle x hy
    rw [coercive_dist_self] at hh
    have hd := le_antisymm hh (he.symm ▸ coercive_dist_nonneg x z)
    have hcy : c y x = 1 := by simp [c, capacityNarrowCutoff, hd]
    exact hcy.symm.le.trans (single_le_sum (f := fun z => c z x) (fun z _ => hc₀ z x) (mem_univ y))
  have hS₀ (x) : 0 < S x := zero_lt_one.trans_le (hS x)
  refine ⟨π, fun x => ?_, fun y x => ⟨div_nonneg (hc₀ y x) (hS₀ x).le, ?_⟩,
    fun y x hx => capacity_narrow_plateau y x (fun h => hx (show c y x / S x = 0 by rw [show c y x = 0 from h, zero_div])), ?_⟩
  · dsimp only [π]
    rw [← sum_div]
    exact div_self (hS₀ x).ne'
  · exact (div_le_one (hS₀ x)).mpr ((hc₁ y x).trans (hS x))
  · intro y x x'
    let A := univ.filter fun z : TorusSite N => blockCutoff b z x ≠ 0
    let A' := univ.filter fun z : TorusSite N => blockCutoff b z x' ≠ 0
    have ht : |S x - S x'| ≤ 8 * C * torusDist x x' / b := by
      change |(∑ z, c z x) - ∑ z, c z x'| ≤ _
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have he : ∑ z, |c z x - c z x'| = ∑ z ∈ A ∪ A', |c z x - c z x'| := by
        symm
        refine sum_subset (subset_univ _) fun z _ hz => ?_
        have hcx : c z x = 0 := by
          by_contra hn
          exact hz (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by
            rw [capacity_narrow_plateau z x hn]; norm_num⟩))
        have hcy : c z x' = 0 := by
          by_contra hn
          exact hz (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
            rw [capacity_narrow_plateau z x' hn]; norm_num⟩))
        rw [hcx, hcy, sub_self, abs_zero]
      rw [he]
      have hcard : ((A ∪ A').card : ℝ) ≤ 2 * C := by
        have h := Nat.cast_le (α := ℝ).mpr (card_union_le A A')
        rw [Nat.cast_add] at h
        linarith only [h, hC' b N x, hC' b N x']
      calc
        _ ≤ ∑ _z ∈ A ∪ A', 4 * torusDist x x' / b :=
          sum_le_sum fun z _ => capacity_narrow_lip z x x'
        _ = ((A ∪ A').card : ℝ) * (4 * torusDist x x' / b) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hcard
          (div_nonneg (mul_nonneg (by norm_num) (coercive_dist_nonneg x x')) (Nat.cast_nonneg b))).trans_eq (by ring)
    have hdiv : π y x - π y x' =
        (c y x - c y x') / S x + c y x' * ((S x' - S x) / (S x * S x')) := by
      dsimp only [π]
      field_simp [(hS₀ x).ne', (hS₀ x').ne']; ring
    rw [hdiv]
    refine (abs_add_le _ _).trans ?_
    have h₁ : |(c y x - c y x') / S x| ≤ 4 * torusDist x x' / b := by
      rw [abs_div, abs_of_pos (hS₀ x)]
      exact (div_le_self (abs_nonneg _) (hS x)).trans (capacity_narrow_lip y x x')
    have h₂ : |c y x' * ((S x' - S x) / (S x * S x'))| ≤ 8 * C * torusDist x x' / b := by
      rw [abs_mul, abs_div, abs_sub_comm (S x') (S x),
        abs_of_nonneg (hc₀ y x'), abs_of_pos (mul_pos (hS₀ x) (hS₀ x'))]
      have hm : 1 ≤ S x * S x' := one_le_mul_of_one_le_of_one_le (hS x) (hS x')
      exact (mul_le_of_le_one_left (by positivity) (hc₁ y x')).trans ((div_le_self (abs_nonneg _) hm).trans ht)
    exact (add_le_add h₁ h₂).trans_eq (by ring)

end Phi44.Proofs
