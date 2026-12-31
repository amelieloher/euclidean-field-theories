module

public import SigmaModel.Statements.Exp.Terms
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Normed

/-! MatrixWalkConvergence (L1604–L1614, L1616–L1625).
The elementary absolute walks dominate the inverse expansion and give a geometric
bound on the matrix insertion count. -/

public section

open scoped Matrix

namespace SigmaModel
namespace MatrixWalkConvergence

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


section OperatorNorm

open scoped Matrix.Norms.Operator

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

private theorem entry_le_opNorm (D : Matrix ι ι ℝ) (x y : ι) : |D x y| ≤ ‖D‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : ‖D x y‖₊ ≤ (Finset.univ : Finset ι).sup fun i => ∑ j, ‖D i j‖₊ :=
    (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ ‖D x j‖₊)) (Finset.mem_univ y)).trans
      (Finset.le_sup (f := fun i => ∑ j, ‖D i j‖₊) (Finset.mem_univ x))
  exact_mod_cast h

private theorem trace_summable (C N : Matrix ι ι ℝ) (x : ι)
    (h : ‖C * N‖ ≤ 1 / 4) :
    Summable fun j => |traceTerm C N j x| := by
  let : Nonempty ι := ⟨x⟩
  refine (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num)).of_nonneg_of_le (fun _ => abs_nonneg _) ?_
  intro j
  unfold traceTerm
  rw [abs_mul, abs_div, abs_pow]
  simp only [abs_neg, abs_one, one_pow]
  have hd : 1 ≤ |2 * ((j : ℝ) + 1)| := by
    rw [abs_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : |((C * N) ^ (j + 1)) x x| ≤ (1 / 4 : ℝ) ^ (j + 1) :=
    (entry_le_opNorm _ _ _).trans ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) h _))
  calc
    1 / |2 * ((j : ℝ) + 1)| * |((C * N) ^ (j + 1)) x x|
        ≤ 1 * |((C * N) ^ (j + 1)) x x| :=
      mul_le_mul_of_nonneg_right (div_le_one (by linarith) |>.mpr hd) (abs_nonneg _)
    _ ≤ (1 / 4 : ℝ) ^ j := by
      rw [one_mul]
      refine hpow.trans ?_
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ)) j]

private theorem tangent_summable {n : ℕ} (b : ℝ) (H C N : Matrix ι ι ℝ)
    (T : ι → Sph n) (z : ι → Amb n) (x : ι)
    (h : ‖C * N‖ ≤ 1 / 4) :
    Summable fun j => |tangentTerm b H C N T z j x| := by
  let : Nonempty ι := ⟨x⟩
  let F := fun y w => |inner ℝ (H y w • tang (T y : Amb n) (T w)) (z y)|
  let B := |b / 2| * (‖C‖ * ∑ y, ∑ w, ∑ w', F x w * F y w')
  refine ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num)).mul_left B).of_nonneg_of_le (fun _ => abs_nonneg _) ?_
  intro j
  have hp (w w' : ι) : |((-(C * N)) ^ j * C) w w'| ≤ (1 / 4 : ℝ) ^ j * ‖C‖ := by
    calc
      _ ≤ ‖(-(C * N)) ^ j * C‖ := entry_le_opNorm _ _ _
      _ ≤ ‖(-(C * N)) ^ j‖ * ‖C‖ := norm_mul_le _ _
      _ ≤ (1 / 4 : ℝ) ^ j * ‖C‖ := by
        refine mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans ?_) (norm_nonneg _)
        rw [norm_neg]
        exact pow_le_pow_left₀ (norm_nonneg _) h _
  unfold tangentTerm
  rw [abs_mul, abs_neg]
  calc
    _ ≤ |b / 2| * ∑ y, ∑ w, ∑ w', (1 / 4 : ℝ) ^ j * ‖C‖ * F x w * F y w' := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w' _ => ?_)
      simp only [abs_mul, F]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hp w w') (abs_nonneg _)) (abs_nonneg _)
    _ = B * (1 / 4 : ℝ) ^ j := by
      simp only [B]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring

end OperatorNorm


/-- Convergence from the elementary nonnegative envelopes on a finite restriction. -/
theorem series_of_envelopes {n : ℕ} (b : ℝ) (A C U B D V : Matrix ι ι ℝ)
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
    let N := chordMat H T
    (Summable fun j => |traceTerm C N j x|) ∧
      ∀ z, Summable fun j => |tangentTerm b H C N T z j x| := by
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
  open scoped Matrix.Norms.Operator in
  have hc : ‖C * chordMat H T‖ ≤ 1 / 4 :=
    opNorm_le_of_rows _ (by norm_num) hr
  exact ⟨trace_summable C _ x hc, fun z => tangent_summable b H C _ T z x hc⟩

end MatrixWalkConvergence
end SigmaModel
