module

public import SigmaModel.Proofs.Gap.Products.Clock
import SigmaModel.Proofs.Cost.Budget.SeriesTools
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three-component weighted variance sum

`GapThreeWeightedSum` follows from the stiffness difference at the terminal
level and a summable geometric bound (P2:L6318–6327).
-/

public section

namespace SigmaModel

open Real

theorem GapThreeWeightedSum.proof : GapThreeWeightedSum.Stmt := by
  intro L hL B η hB hη hηπ
  have hL₁ : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hB₀ := zero_lt_one.trans_le hB
  let k := 3 * η / (2 * π)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk₂ : k < 2 := by
    apply (div_lt_iff₀ (show 0 < 2 * π by positivity)).mpr
    simpa only [show (2 : ℝ) * (2 * π) = 4 * π by ring] using hηπ
  have hcoef : 2 * π * k = 3 * η := by
    dsimp [k]
    field_simp [pi_ne_zero]
  let q := (L : ℝ) ^ (k - 2)
  have hq : 0 < q := by dsimp [q]; positivity
  let c := log L + 2 * B
  have hc : 0 ≤ c := add_nonneg (log_nonneg hL₁.le) (by positivity)
  let f := fun j : ℕ => q ^ j * (1 + c * ((j : ℝ) + 1)) ^ (k + 1)
  have hf : Summable f := CostBudget.summable_geometric_affine_rpow
    hq (rpow_lt_one_of_one_lt_of_neg hL₁ (sub_neg.mpr hk₂)) hc (by positivity)
  have hf₀ (j : ℕ) : 0 < f j := by
    dsimp [f]
    positivity
  let S := ∑' j, f j
  have hS : 0 < S := (hf₀ 0).trans_le (hf.le_tsum 0 fun j _ => (hf₀ j).le)
  refine ⟨1, le_rfl, ?_⟩
  intro H hH
  let K := exp (3 * η * (H + B)) * (B * exp (2 * B * k))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * S, mul_pos hK hS, ?_⟩
  intro β _ J b G h
  have hG : 0 < G J := (h.2.2.2.2.1 J le_rfl).2.1
  have hterminal : exp (3 * η * b J) ≤ exp (3 * η * (H + B)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2.2.2.1 (by positivity))
  have hterm (i : ℕ) (hi : i ≤ J) :
      (G i * exp (3 * η * b i)) / G J ≤ K * f (J - i) := by
    calc
      _ = exp (3 * η * b J) * (exp (2 * π * k * (b i - b J)) * (G i / G J)) := by
        rw [show 3 * η * b i = 3 * η * b J + 2 * π * k * (b i - b J) by rw [hcoef]; ring,
          exp_add]
        ring
      _ ≤ exp (3 * η * (H + B)) * ((B * exp (2 * B * k)) * f (J - i)) := by
        apply mul_le_mul hterminal _ _ (exp_nonneg _)
        · simpa only [f, q, c, mul_assoc] using
            GapInsertionProduct.weighted_gradient_ratio_le h hL₁.le hB₀ hH hk hi le_rfl
        · exact mul_nonneg (exp_nonneg _) (div_nonneg (h.2.2.2.2.1 i hi).2.1.le hG.le)
      _ = _ := by rw [← mul_assoc]
  have hreflect :
      (∑ i ∈ Finset.range (J + 1), f (J - i)) = ∑ i ∈ Finset.range (J + 1), f i := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (J + 1)
  apply (div_le_iff₀ hG).mp
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ i ∈ Finset.range (J + 1), K * f (J - i) :=
      Finset.sum_le_sum fun i hi => hterm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = K * ∑ i ∈ Finset.range (J + 1), f i := by rw [← Finset.mul_sum, hreflect]
    _ ≤ K * S := mul_le_mul_of_nonneg_left
      (hf.sum_le_tsum _ fun j _ => (hf₀ j).le) hK.le

end SigmaModel
