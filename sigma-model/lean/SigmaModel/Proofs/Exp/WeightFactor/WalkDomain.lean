module

public import SigmaModel.Statements.Exp.Terms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Operator-norm domain of restricted walks (L7071–L7078).
The majorant argument is the one in this repository's Exp/Walks/Convergence.lean.
-/

public section

namespace SigmaModel.WeightFactor

open scoped Matrix Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem mul_majorant {A B D E : Matrix ι ι ℝ}
    (hA : ∀ x y, |A x y| ≤ D x y) (hB : ∀ x y, |B x y| ≤ E x y)
    (x y : ι) : |(A * B) x y| ≤ (D * E) x y := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hA x i) (hB i y) (abs_nonneg _) ((abs_nonneg _).trans (hA x i))

private theorem pow_majorant {U V : Matrix ι ι ℝ}
    (hU : ∀ x y, |U x y| ≤ V x y) (k : ℕ) (x y : ι) :
    |(U ^ k) x y| ≤ (V ^ k) x y := by
  induction k generalizing x y with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_majorant ih hU x y


private theorem inverse_majorant {U A V B : Matrix ι ι ℝ}
    (hu : IsUnit (1 + U)) (hU : ∀ x y, |-U x y| ≤ V x y)
    (hA : ∀ x y, |A x y| ≤ B x y)
    (hs : ∀ x y, Summable fun k : ℕ => (V ^ k * B) x y) (x y : ι) :
    |((1 + U)⁻¹ * A) x y| ≤ ∑' k : ℕ, (V ^ k * B) x y := by
  let f := fun k : ℕ => (-U) ^ k * A
  have hb (k : ℕ) (i j : ι) : |f k i j| ≤ (V ^ k * B) i j :=
    mul_majorant (pow_majorant hU k) hA i j
  have hsum (i j : ι) : Summable fun k => f k i j :=
    (hs i j).of_norm_bounded fun k => by simpa [Real.norm_eq_abs] using hb k i j
  let F : Matrix ι ι ℝ := Matrix.of fun i j => ∑' k, f k i j
  have hshift (i j : ι) : ((-U) * F) i j = ∑' k, f (k + 1) i j := by
    simp only [Matrix.mul_apply, F, Matrix.of_apply]
    simp_rw [← (hsum _ _).tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun l _ => (hsum l j).mul_left ((-U) i l))]
    congr 1
    funext k
    change ((-U) * f k) i j = _
    simp only [f, ← mul_assoc, ← pow_succ']
  have hF : (1 + U) * F = A := by
    ext i j
    rw [add_mul, one_mul]
    have he := (hsum i j).tsum_eq_zero_add
    rw [Matrix.add_apply]
    have hh : (U * F) i j = -(∑' k, f (k + 1) i j) := by
      rw [← hshift, Matrix.neg_mul, Matrix.neg_apply, neg_neg]
    rw [hh]
    change (∑' k, f k i j) + _ = _
    rw [he]
    simp [f]
  have heq : (1 + U)⁻¹ * A = F := by
    rw [← hF, Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
  rw [heq]
  change |∑' k, f k x y| ≤ _
  have hnorm : Summable fun k => ‖f k x y‖ :=
    (hs x y).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      simpa [Real.norm_eq_abs] using hb k x y
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hb k x y) (hs x y))


omit [DecidableEq ι] in
private theorem contracted_rows {C N D : Matrix ι ι ℝ} (W : ℕ → Matrix ι ι ℝ)
    (hC : ∀ x y, |C x y| ≤ D x y)
    (hN : ∀ x y, |N x y| ≤ ∑' k, W k x y)
    (hs : ∀ x y, Summable fun k => W k x y)
    {a ε K : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hsmall : a + K * ε ≤ 1 / 8)
    (hzero : ∀ x, ∑ y, (D * W 0) x y ≤ a)
    (hpos : ∀ k : ℕ, 1 ≤ k → ∀ x, ∑ y, (D * W k) x y ≤ K * ε ^ k)
    (x : ι) : ∑ y, |(C * N) x y| ≤ 1 / 4 := by
  let Q : Matrix ι ι ℝ := Matrix.of fun i j => ∑' k, W k i j
  have hs' (y : ι) : Summable fun k => (D * W k) x y := by
    simp only [Matrix.mul_apply]
    exact summable_sum (s := Finset.univ) fun i _ => (hs i y).mul_left _
  have hs'' : Summable fun k => ∑ y, (D * W k) x y :=
    summable_sum (s := Finset.univ) fun y _ => hs' y
  have he (y : ι) : (D * Q) x y = ∑' k, (D * W k) x y := by
    simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    simp_rw [← (hs _ _).tsum_mul_left]
    rw [Summable.tsum_finsetSum fun i _ => (hs i y).mul_left _]
  have hg : Summable fun k : ℕ => K * ε ^ k :=
    (summable_geometric_of_lt_one hε (by linarith)).mul_left K
  have hg' : Summable fun k : ℕ => K * ε ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr hg
  calc
    ∑ y, |(C * N) x y| ≤ ∑ y, (D * Q) x y :=
      Finset.sum_le_sum fun y _ => mul_majorant hC hN x y
    _ = ∑' k, ∑ y, (D * W k) x y := by
      simp_rw [he]
      exact (Summable.tsum_finsetSum fun y _ => hs' y).symm
    _ = (∑ y, (D * W 0) x y) + ∑' k : ℕ, ∑ y, (D * W (k + 1)) x y :=
      hs''.tsum_eq_zero_add
    _ ≤ a + ∑' k : ℕ, K * ε ^ (k + 1) := by
      refine add_le_add (hzero x) ?_
      exact ((summable_nat_add_iff 1).mpr hs'').tsum_le_tsum
        (fun k => hpos (k + 1) (by omega) x) hg'
    _ = a + K * ε * (1 - ε)⁻¹ := by
      simp_rw [pow_succ', ← mul_assoc K ε]
      rw [((summable_geometric_of_lt_one hε (by linarith))).tsum_mul_left,
        tsum_geometric_of_lt_one hε (by linarith)]
    _ ≤ 1 / 4 := by
      have hinv : (1 - ε)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      have := mul_le_mul_of_nonneg_left hinv (mul_nonneg hK hε)
      linarith

private theorem opNorm_le_of_rows (D : Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ x, ∑ y, |D x y| ≤ q) : ‖D‖ ≤ q := by
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup fun i => ∑ j, ‖D i j‖₊ : NNReal) : ℝ) ≤ q
  lift q to NNReal using hq
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using h i

/-- The elementary walk envelopes give a contraction for the closed-form matrix readout. -/
theorem contraction_of_envelopes {n : ℕ} (A C U B D V : Matrix ι ι ℝ)
    (T : ι → Sph n) (x : ι) (residual : Bool)
    (hu : IsUnit (1 + U))
    (hA : ∀ i j, |A i j| ≤ B i j) (hC : ∀ i j, |C i j| ≤ D i j)
    (hU : ∀ i j, |-U i j| ≤ V i j)
    {a ε K : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (hsmall : a + K * ε ≤ 1 / 8)
    (hs : ∀ i j, Summable fun k : ℕ => (V ^ k * B) i j)
    (hzero : ∀ i, ∑ j, (D * (Matrix.of (fun v w =>
        (V ^ (0 : ℕ) * B) v w / 2 * ‖(T v : Amb n) - T w‖ ^ 2) : Matrix ι ι ℝ)) i j ≤ a)
    (hpos : ∀ k : ℕ, 1 ≤ k → ∀ i, ∑ j, (D * (Matrix.of (fun v w =>
        (V ^ k * B) v w / 2 * ‖(T v : Amb n) - T w‖ ^ 2) : Matrix ι ι ℝ)) i j ≤ K * ε ^ k) :
    let H := if residual then (1 + U)⁻¹ * A else A
    ‖C * chordMat H T‖ ≤ 1 / 4 := by
  let H := if residual then (1 + U)⁻¹ * A else A
  let W := fun k : ℕ => Matrix.of fun v w =>
    (V ^ k * B) v w / 2 * ‖(T v : Amb n) - T w‖ ^ 2
  have hnonneg (k : ℕ) (i j : ι) : 0 ≤ (V ^ k * B) i j :=
    (abs_nonneg _).trans (mul_majorant (pow_majorant hU k) hA i j)
  have hW (k : ℕ) (i j : ι) : 0 ≤ W k i j :=
    mul_nonneg (div_nonneg (hnonneg k i j) (by norm_num)) (sq_nonneg _)
  have ha : 0 ≤ a := by
    refine le_trans (Finset.sum_nonneg fun j _ => ?_) (hzero x)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg ((abs_nonneg _).trans (hC x i)) (hW 0 i j)
  have hε' : ε ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right hK hε
    linarith
  have hH (i j : ι) : |H i j| ≤ ∑' k, (V ^ k * B) i j := by
    cases residual
    · exact (hA i j).trans (by
        simpa using (hs i j).le_tsum 0 (fun k _ => hnonneg k i j))
    · exact inverse_majorant hu hU hA hs i j
  have hWs (i j : ι) : Summable fun k => W k i j := by
    simpa [W, div_eq_mul_inv, mul_assoc] using
      (hs i j).mul_right ((2 : ℝ)⁻¹ * ‖(T i : Amb n) - T j‖ ^ 2)
  have hN (i j : ι) : |chordMat H T i j| ≤ ∑' k, W k i j := by
    simp only [chordMat, abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg ‖(T i : Amb n) - T j‖)]
    have he : ∑' k, W k i j = (∑' k, (V ^ k * B) i j) / 2 *
        ‖(T i : Amb n) - T j‖ ^ 2 := by
      simp only [W, Matrix.of_apply, div_eq_mul_inv, mul_assoc]
      exact (hs i j).tsum_mul_right _
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hH i j) (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg _)
  have hr := contracted_rows W hC hN hWs hε hε' (by linarith : 0 ≤ K) ha hsmall hzero hpos
  exact opNorm_le_of_rows _ (by norm_num) hr

end SigmaModel.WeightFactor
