module

public import SigmaModel.Proofs.Drift.FiniteSide.Support
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Centered displacement error in `DriftFiniteSide`

The kinetic coefficient in L2664–L2666 uses the plane displacement.
The centered representative in L2673 has the same square on the short part.
-/

public section

namespace SigmaModel.DriftFiniteSide

private theorem square_le_exp {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ 2 ≤ (2 / a ^ 2) * Real.exp (a * x) := by
  have h := Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx) 2
  norm_num [mul_pow] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos ha 2)).mpr
  linarith

theorem centered_weight_error {w : ℕ} [NeZero w] {a : ℝ} (ha : 0 < a) (x : Lattice) :
    |sqNorm ((Periods.square w w).proj x) - euclNorm x ^ 2| ≤
      (2 / (a / 2) ^ 2) * Real.exp (a * euclNorm x) * Real.exp (-(a * w / 4)) := by
  by_cases hx : euclNorm x ≤ (w : ℝ) / 2
  · rw [sqNorm_proj_eq_of_near x hx, sub_self, abs_zero]
    positivity
  · rw [abs_of_nonpos (sub_nonpos.mpr (sqNorm_proj_le x)), neg_sub]
    have hq : 0 ≤ sqNorm ((Periods.square w w).proj x) := by unfold sqNorm; positivity
    have h := square_le_exp (half_pos ha) (Real.sqrt_nonneg _ : 0 ≤ euclNorm x)
    refine (sub_le_self _ hq).trans (h.trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hxa : (w : ℝ) / 2 * a ≤ euclNorm x * a :=
      mul_le_mul_of_nonneg_right (le_of_not_ge hx) ha.le
    change a / 2 * euclNorm x ≤ a * euclNorm x + -(a * (w : ℝ) / 4)
    linarith only [hxa]

open Classical in
theorem folded_weight_error {w : ℕ} [NeZero w] {a B : ℝ} (ha : 0 < a) (κ : Lattice → ℝ)
    (hB : ∀ S : Finset Lattice, ∑ x ∈ S, |κ x| * Real.exp (a * euclNorm x) ≤ B) :
    |(∑ y : Site w w, sqNorm y *
        (∑' x : {x : Lattice // (Periods.square w w).proj x = y}, κ x)) -
        ∑' x, euclNorm x ^ 2 * κ x| ≤
      ((2 / (a / 2) ^ 2) * B) * Real.exp (-(a * w / 4)) := by
  let T := Periods.square w w
  let W (x : Lattice) := |κ x| * Real.exp (a * euclNorm x)
  let K := 2 / (a / 2) ^ 2
  let E := Real.exp (-(a * (w : ℝ) / 4))
  have hW : Summable W := summable_of_sum_le (fun x => by dsimp [W]; positivity) hB
  have hs (x : Lattice) : euclNorm x ^ 2 ≤ K * Real.exp (a * euclNorm x) := by
    have h := square_le_exp (half_pos ha) (Real.sqrt_nonneg _ : 0 ≤ euclNorm x)
    change euclNorm x ^ 2 ≤ K * Real.exp ((a / 2) * euclNorm x) at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h' : 0 ≤ a * euclNorm x := mul_nonneg ha.le (Real.sqrt_nonneg _)
      linarith only [h'])) (by dsimp [K]; positivity))
  have hplane : Summable fun x => euclNorm x ^ 2 * κ x :=
    (hW.mul_left K).of_norm_bounded fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (K * Real.exp (a * euclNorm x)) * |κ x| :=
          mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)
        _ = K * W x := by unfold W; ring
  have htorus : Summable fun x => sqNorm (T.proj x) * κ x :=
    (hW.mul_left K).of_norm_bounded fun x => by
      have hq : 0 ≤ sqNorm (T.proj x) := by unfold sqNorm; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
      calc
        _ ≤ (K * Real.exp (a * euclNorm x)) * |κ x| :=
          mul_le_mul_of_nonneg_right ((sqNorm_proj_le x).trans (hs x)) (abs_nonneg _)
        _ = K * W x := by unfold W; ring
  have heq : (∑ y : Site w w, sqNorm y * (∑' x : {x : Lattice // T.proj x = y}, κ x)) =
      ∑' x, sqNorm (T.proj x) * κ x := by
    rw [← (htorus.hasSum.tsum_fiberwise T.proj).tsum_eq, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by rw [x.property]
  rw [heq, ← htorus.tsum_sub hplane]
  have hdom (x : Lattice) :
      ‖sqNorm (T.proj x) * κ x - euclNorm x ^ 2 * κ x‖ ≤ (K * E) * W x := by
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (K * Real.exp (a * euclNorm x) * E) * |κ x| :=
        mul_le_mul_of_nonneg_right (centered_weight_error ha x) (abs_nonneg _)
      _ = (K * E) * W x := by unfold W; ring
  have hnorm := (hW.mul_left (K * E)).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum hdom (hW.mul_left (K * E))).trans ?_)
  rw [tsum_mul_left]
  calc
    _ ≤ (K * E) * B := mul_le_mul_of_nonneg_left (hW.tsum_le_of_sum_le hB)
      (by dsimp [K, E]; positivity)
    _ = _ := by dsimp [K, E]; ring

end SigmaModel.DriftFiniteSide
