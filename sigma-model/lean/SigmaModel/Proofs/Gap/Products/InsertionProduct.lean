module

public import SigmaModel.Proofs.Gap.Products.Clock
import SigmaModel.Proofs.Cost.Budget.SeriesTools
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three-component insertion products

`GapInsertionProduct` follows by telescoping over the insertion levels and
absorbing the stiffness ratio into the geometric rate (P2:L6277–6290).
-/

public section

namespace SigmaModel

open Real

private theorem GapInsertionProduct.telescope {L l t : ℕ} {η : ℝ} {b G : ℕ → ℝ} (hlt : l ≤ t)
    (hG : ∀ i ≤ t, G i ≠ 0) :
    (∏ i ∈ Finset.Ico l t, gapInsertionFactor L η b G i) =
      (2 / (L : ℝ) ^ 2) ^ (t - l) * exp ((4 * π + 2 * η) * (b l - b t)) * (G l / G t) := by
  induction t, hlt using Nat.le_induction with
  | base =>
    simp [hG l le_rfl]
  | succ t hlt ih =>
    rw [Finset.prod_Ico_succ_top hlt, ih (fun i hi => hG i (Nat.le_succ_of_le hi)),
      gapInsertionFactor, show t + 1 - l = t - l + 1 by omega, pow_succ]
    rw [show (4 * π + 2 * η) * (b l - b (t + 1)) =
      (4 * π + 2 * η) * (b l - b t) + (4 * π + 2 * η) * (b t - b (t + 1)) by ring, exp_add]
    generalize 2 / (L : ℝ) ^ 2 = d
    field_simp [hG t (Nat.le_succ _), hG (t + 1) le_rfl]
    ring

theorem GapInsertionProduct.proof : GapInsertionProduct.Stmt := by
  intro L hL B η ρ hB hη _ hqρ _
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₀ := zero_lt_one.trans_le hL₁
  have hB₀ := zero_lt_one.trans_le hB
  let k := 2 + η / π
  let c := log L + 2 * B
  let q := 2 * (L : ℝ) ^ (-2 + η / π)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hc : 0 ≤ c := add_nonneg (log_nonneg hL₁) (by positivity)
  have hq : 0 < q := by dsimp [q]; positivity
  have hρ := hq.trans hqρ
  let f := fun j : ℕ => (q / ρ) ^ j * (1 + c * ((j : ℝ) + 1)) ^ (k + 1)
  have hf : Summable f := CostBudget.summable_geometric_affine_rpow
    (div_pos hq hρ) ((div_lt_one hρ).mpr hqρ) hc (by positivity)
  have hf₀ (j : ℕ) : 0 < f j := by
    dsimp [f]
    positivity
  let S := ∑' j, f j
  have hS : 0 < S := (hf₀ 0).trans_le (hf.le_tsum 0 fun j _ => (hf₀ j).le)
  let K := B * exp (2 * B * k)
  have hK : 0 < K := by dsimp [K]; positivity
  have hrate : (2 / (L : ℝ) ^ 2) * ((L : ℝ) ^ (k - 2)) = q := by
    have hk' : k - 2 = η / π := by dsimp [k]; ring
    dsimp [q]
    rw [hk', show -2 + η / π = η / π - 2 by ring, rpow_sub hL₀, rpow_ofNat]
    ring
  refine ⟨K * S, 1, mul_pos hK hS, le_rfl, ?_⟩
  intro H hH β _ J b G h l t hlt ht
  let m := t - l
  let A := 1 + c * ((m : ℝ) + 1)
  have hpoly : q ^ m * A ^ (k + 1) ≤ S * ρ ^ m := by
    apply (div_le_iff₀ (pow_pos hρ m)).mp
    simpa only [f, A, div_pow, div_mul_eq_mul_div] using
      (show f m ≤ S from hf.le_tsum m fun j _ => (hf₀ j).le)
  have hG (i : ℕ) (hi : i ≤ t) : G i ≠ 0 := (h.2.2.2.2.1 i (hi.trans ht)).2.1.ne'
  have hcoef : 4 * π + 2 * η = 2 * π * k := by
    dsimp [k]
    field_simp [pi_ne_zero]
    ring
  rw [GapInsertionProduct.telescope hlt hG, hcoef, mul_assoc]
  calc
    _ ≤ (2 / (L : ℝ) ^ 2) ^ m * (K * ((L : ℝ) ^ (k - 2)) ^ m * A ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (weighted_gradient_ratio_le h hL₁ hB₀ hH hk hlt ht)
        (by positivity)
    _ = K * (q ^ m * A ^ (k + 1)) := by rw [← hrate, mul_pow]; ring
    _ ≤ K * (S * ρ ^ m) := mul_le_mul_of_nonneg_left hpoly hK.le
    _ = _ := by ring

end SigmaModel
