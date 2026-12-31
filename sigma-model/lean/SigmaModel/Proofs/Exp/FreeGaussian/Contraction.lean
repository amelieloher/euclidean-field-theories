module

public import SigmaModel.Defs.Exp.Terms
import SigmaModel.Proofs.Obs.Window.Walks
import Mathlib.Analysis.Matrix.Normed

/-! # Contraction of the full-region walks (L1143–L1152, L1604–L1634). -/

public section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.FreeGaussian

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
private theorem abs_mul_le {X Y P Q : Matrix ι ι ℝ}
    (hP : ∀ i j, |X i j| ≤ P i j) (hQ : ∀ i j, |Y i j| ≤ Q i j) (i j : ι) :
    |(X * Y) i j| ≤ (P * Q) i j := ObsWindow.abs_mul_entry_le hP hQ i j

private theorem abs_pow_le {X P : Matrix ι ι ℝ} (hP : ∀ i j, |X i j| ≤ P i j)
    (k : ℕ) (i j : ι) : |(X ^ k) i j| ≤ (P ^ k) i j := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ k ih => rw [pow_succ, pow_succ]; exact abs_mul_le ih hP i j

private theorem inverse_bound (U A V B : Matrix ι ι ℝ)
    (hU : ‖U‖ < 1) (hu : ∀ i j, |U i j| ≤ V i j) (ha : ∀ i j, |A i j| ≤ B i j)
    (hs : ∀ i j, Summable fun k : ℕ => (V ^ k * B) i j) (i j : ι) :
    |((1 + U)⁻¹ * A) i j| ≤ ∑' k : ℕ, (V ^ k * B) i j := by
  have hn : ‖-U‖ < 1 := by simpa only [norm_neg] using hU
  have he : (1 - -U)⁻¹ = Ring.inverse (1 - -U) :=
    Matrix.inv_eq_right_inv (Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one hn))
  have hg := hasSum_geom_series_inverse (-U) hn
  rw [← he, sub_neg_eq_add] at hg
  have ht := (hg.mul_right A).map (Matrix.entryAddMonoidHom ℝ i j)
    (continuous_id.matrix_elem i j)
  have hb (k : ℕ) : |((-U) ^ k * A) i j| ≤ (V ^ k * B) i j :=
    abs_mul_le (abs_pow_le (fun i j => by simpa only [Matrix.neg_apply, abs_neg] using hu i j) k)
      ha i j
  have hs' : Summable fun k => ‖((-U) ^ k * A) i j‖ :=
    (hs i j).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hb k)
  change HasSum (fun k : ℕ => ((-U) ^ k * A) i j) (((1 + U)⁻¹ * A) i j) at ht
  rw [← ht.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum
    (fun k => by simpa [Real.norm_eq_abs] using hb k) (hs i j))

theorem contracted_rows (A C U B D V : Matrix ι ι ℝ) (T : ι → Sph n)
    (hU : ‖U‖ < 1) (ha : ∀ i j, |A i j| ≤ B i j) (hc : ∀ i j, |C i j| ≤ D i j)
    (hu : ∀ i j, |U i j| ≤ V i j) {a ε K : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hsmall : a + K * ε ≤ 1 / 8) (ha₀ : 0 ≤ a)
    (hs : ∀ i j, Summable fun k : ℕ => (V ^ k * B) i j)
    (hzero : ∀ i, ∑ j, (D * (Matrix.of (fun v w =>
      B v w / 2 * ‖(T v : Amb n) - T w‖ ^ 2) : Matrix ι ι ℝ)) i j ≤ a)
    (hpos : ∀ k : ℕ, 1 ≤ k → ∀ i, ∑ j, (D * (Matrix.of (fun v w =>
      (V ^ k * B) v w / 2 * ‖(T v : Amb n) - T w‖ ^ 2) : Matrix ι ι ℝ)) i j ≤ K * ε ^ k)
    (residual : Bool) (x : ι) :
    ∑ y, |(C * chordMat (if residual then (1 + U)⁻¹ * A else A) T) x y| ≤ 1 / 4 := by
  let H := if residual then (1 + U)⁻¹ * A else A
  let W (k : ℕ) := Matrix.of fun v w => (V ^ k * B) v w / 2 * ‖(T v : Amb n) - T w‖ ^ 2
  let Q := Matrix.of fun i j => ∑' k, W k i j
  have hB k i j : 0 ≤ (V ^ k * B) i j :=
    (abs_nonneg _).trans (abs_mul_le (abs_pow_le hu k) ha i j)
  have hH i j : |H i j| ≤ ∑' k : ℕ, (V ^ k * B) i j := by
    cases residual
    · exact (ha i j).trans (by simpa using (hs i j).le_tsum 0 (fun k _ => hB k i j))
    · exact inverse_bound U A V B hU hu ha hs i j
  have hsW i j : Summable fun k => W k i j := by
    simpa [W, div_eq_mul_inv, mul_assoc] using
      (hs i j).mul_right ((2 : ℝ)⁻¹ * ‖(T i : Amb n) - T j‖ ^ 2)
  have hN i j : |chordMat H T i j| ≤ Q i j := by
    simp only [chordMat, abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg ‖(T i : Amb n) - T j‖), Q, Matrix.of_apply]
    have he : ∑' k, W k i j = (∑' k, (V ^ k * B) i j) / 2 * ‖(T i : Amb n) - T j‖ ^ 2 := by
      simp only [W, Matrix.of_apply, div_eq_mul_inv, mul_assoc]
      exact (hs i j).tsum_mul_right _
    rw [he]
    gcongr
    exact hH i j
  have hsD (y : ι) : Summable fun k => (D * W k) x y := by
    simp only [Matrix.mul_apply]
    exact summable_sum fun i _ => (hsW i y).mul_left _
  have hs' : Summable fun k => ∑ y, (D * W k) x y :=
    summable_sum fun y _ => hsD y
  have he (y : ι) : (D * Q) x y = ∑' k, (D * W k) x y := by
    simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    simp_rw [← (hsW _ _).tsum_mul_left]
    exact (Summable.tsum_finsetSum fun i _ => (hsW i y).mul_left _).symm
  have hε' : ε ≤ 1 / 8 := by nlinarith
  calc
    _ ≤ ∑ y, (D * Q) x y := Finset.sum_le_sum fun y _ => abs_mul_le hc hN x y
    _ = ∑' k, ∑ y, (D * W k) x y := by
      simp_rw [he]
      exact (Summable.tsum_finsetSum fun y _ => hsD y).symm
    _ = (∑ y, (D * W 0) x y) + ∑' k : ℕ, ∑ y, (D * W (k + 1)) x y := hs'.tsum_eq_zero_add
    _ ≤ a + ∑' k : ℕ, K * ε ^ (k + 1) := by
      refine add_le_add (by simpa [W] using hzero x) ?_
      exact ((summable_nat_add_iff 1).mpr hs').tsum_le_tsum
        (fun k => hpos (k + 1) (by omega) x)
        ((summable_nat_add_iff 1).mpr ((summable_geometric_of_lt_one hε (by linarith)).mul_left K))
    _ = a + K * ε * (1 - ε)⁻¹ := by
      simp_rw [pow_succ', ← mul_assoc K ε]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hε (by linarith)]
    _ ≤ 1 / 4 := by
      have hinv : (1 - ε)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      have := mul_le_mul_of_nonneg_left hinv (mul_nonneg (by linarith : 0 ≤ K) hε)
      linarith

end SigmaModel.FreeGaussian

