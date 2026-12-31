module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Summation of the coarse and fine scale estimates in paper lines 3230–3234. -/

namespace Phi44.Proofs

open Finset

/-- The spatial decay supplied by three integrations by parts on one annulus. -/
@[expose] public noncomputable def covariance_annulusDecay (b r : ℝ) (i : ℕ) : ℝ :=
  (b ^ i)⁻¹ ^ 2 * min 1 ((b ^ i / r) ^ 3)

private theorem summable_shifted_square_geometric {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (c : ℝ) :
    Summable (fun n : ℕ => (c + (n : ℝ)) ^ 2 * q ^ n) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (2 * c)
  have h0 := (summable_geometric_of_norm_lt_one hn).mul_left (c ^ 2)
  convert (h2.add h1).add h0 using 1
  funext n
  simp only [pow_one]
  ring

private theorem coarse_bound {b r : ℝ} {m i : ℕ} (hb : 1 < b) (hi : i ≤ m) (hr : b ^ m ≤ r) :
    (1 + |(i : ℝ) - m|) ^ 2 * covariance_annulusDecay b r i ≤
      ((1 + ((m - i : ℕ) : ℝ)) ^ 2 * (b⁻¹) ^ (m - i)) / r ^ 2 := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hr₀ : 0 < r := (pow_pos hb₀ m).trans_le hr
  have hbᵢ : 0 < b ^ i := pow_pos hb₀ i
  have he : b ^ i ≤ r * b⁻¹ ^ (m - i) := by
    calc
      _ = b ^ m * b⁻¹ ^ (m - i) := by
        have hpow : b ^ m = b ^ i * b ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le hi]
        rw [hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hb₀.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
  have hd : |(i : ℝ) - m| = ((m - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hi, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi))]
  rw [covariance_annulusDecay, hd]
  have hg : (b ^ i)⁻¹ ^ 2 * (b ^ i / r) ^ 3 = b ^ i / r ^ 3 := by
    field_simp [hb₀.ne', hr₀.ne']
  calc
    _ ≤ (1 + ((m - i : ℕ) : ℝ)) ^ 2 * ((b ^ i)⁻¹ ^ 2 * (b ^ i / r) ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      rw [hg]
      exact (mul_div_assoc _ _ _).symm
    _ ≤ (1 + ((m - i : ℕ) : ℝ)) ^ 2 * (r * b⁻¹ ^ (m - i)) / r ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp [hr₀.ne']

private theorem fine_bound {b r : ℝ} (m j : ℕ) (hb : 1 < b) (hr₀ : 0 < r) (hr : r ≤ b ^ (m + 1)) :
    (1 + |((j + (m + 1) : ℕ) : ℝ) - m|) ^ 2 * covariance_annulusDecay b r (j + (m + 1)) ≤
      ((2 + (j : ℝ)) ^ 2 * (b⁻¹ ^ 2) ^ j) / r ^ 2 := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have he : (b ^ (j + (m + 1)))⁻¹ ^ 2 ≤ (b⁻¹ ^ 2) ^ j / r ^ 2 := by
    rw [pow_add, mul_inv, mul_pow, ← inv_pow, pow_right_comm b⁻¹ j 2, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [inv_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hb₀.le _)) (inv_anti₀ hr₀ hr) 2
  have hj : |((j + (m + 1) : ℕ) : ℝ) - m| = 1 + (j : ℝ) := by
    push_cast
    rw [show (j : ℝ) + ((m : ℝ) + 1) - m = 1 + j by ring, abs_of_nonneg (by positivity)]
  rw [covariance_annulusDecay, hj, ← add_assoc, show (1 + 1 : ℝ) = 2 by norm_num]
  calc
    _ ≤ (2 + (j : ℝ)) ^ 2 * ((b ^ (j + (m + 1)))⁻¹ ^ 2 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_one, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- The weighted decay sequence is summable, with total controlled by the
inverse square of the distance and a constant independent of the scale. -/
public theorem covariance_position_series {b : ℝ} (hb : 1 < b) :
    ∃ B > (0 : ℝ), ∀ (m : ℕ) (r : ℝ), b ^ m ≤ r → r < b ^ (m + 1) →
      let f (i : ℕ) := (1 + |(i : ℝ) - m|) ^ 2 * covariance_annulusDecay b r i
      Summable f ∧ (∑' i, f i) ≤ B / r ^ 2 := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hi : b⁻¹ < 1 := (inv_lt_one₀ hb₀).mpr hb
  have hi₀ : 0 ≤ b⁻¹ := inv_nonneg.mpr hb₀.le
  let L (n : ℕ) := (1 + (n : ℝ)) ^ 2 * (b⁻¹) ^ n
  let U (n : ℕ) := (2 + (n : ℝ)) ^ 2 * (b⁻¹ ^ 2) ^ n
  have hL : Summable L := summable_shifted_square_geometric hi₀ hi 1
  have hU : Summable U := summable_shifted_square_geometric (sq_nonneg _)
    ((pow_lt_pow_left₀ hi hi₀ two_ne_zero).trans_eq (one_pow _)) 2
  have hL₀ : ∀ n, 0 ≤ L n := fun _ => by unfold L; positivity
  have hU₀ : ∀ n, 0 ≤ U n := fun _ => by unfold U; positivity
  let B := (∑' n, L n) + (∑' n, U n) + 1
  have hLsum : 0 ≤ ∑' n, L n := tsum_nonneg hL₀
  have hUsum : 0 ≤ ∑' n, U n := tsum_nonneg hU₀
  refine ⟨B, by dsimp only [B]; linarith only [hLsum, hUsum], ?_⟩
  intro m r hr hr' f
  have hr₀ : 0 < r := (pow_pos hb₀ m).trans_le hr
  have hf₀ (i : ℕ) : 0 ≤ f i := by
    dsimp only [f, covariance_annulusDecay]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity)))
  have ht (i : ℕ) : f (i + (m + 1)) ≤ U i / r ^ 2 := fine_bound m i hb hr₀ hr'.le
  have htail : Summable (fun i => f (i + (m + 1))) :=
    Summable.of_nonneg_of_le (fun i => hf₀ _) ht (hU.div_const _)
  have hf : Summable f := (summable_nat_add_iff (m + 1)).mp htail
  refine ⟨hf, ?_⟩
  rw [← hf.sum_add_tsum_nat_add (m + 1)]
  have hcoarse : ∑ i ∈ range (m + 1), f i ≤ (∑' i, L i) / r ^ 2 := by
    calc
      _ ≤ ∑ i ∈ range (m + 1), L (m - i) / r ^ 2 :=
        sum_le_sum fun i hi' => coarse_bound hb (Nat.le_of_lt_succ (mem_range.mp hi')) hr
      _ = ∑ i ∈ range (m + 1), L i / r ^ 2 := by
        simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun i => L i / r ^ 2) (m + 1)
      _ ≤ (∑' i, L i) / r ^ 2 := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (hL.sum_le_tsum _ (fun i _ => hL₀ i)) (sq_nonneg _)
  have hfine : (∑' i, f (i + (m + 1))) ≤ (∑' i, U i) / r ^ 2 := by
    rw [← tsum_div_const]
    exact htail.tsum_le_tsum ht (hU.div_const _)
  calc
    _ ≤ (∑' i, L i) / r ^ 2 + (∑' i, U i) / r ^ 2 := add_le_add hcoarse hfine
    _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end Phi44.Proofs
