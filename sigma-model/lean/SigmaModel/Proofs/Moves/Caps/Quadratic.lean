module

public import SigmaModel.Defs.Spins
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Quadratic-form bounds for the curvature caps at P2:L1592. -/

public section

namespace SigmaModel.MoveCaps

open scoped BigOperators

/-- The bilinear form in Euclidean coordinates. -/
@[expose] noncomputable def matrixPair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Amb n) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

private theorem pair_smul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x y : Amb n) :
    matrixPair A (c • x) y = c * matrixPair A x y := by
  simp only [matrixPair, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pair_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x y : Amb n) :
    matrixPair A x (c • y) = c * matrixPair A x y := by
  simp only [matrixPair, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem normalize_vector {n : ℕ} (x : Amb n) (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- A bound on the unit sphere yields the homogeneous quadratic bound. -/
theorem matrixPair_diag_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ} (h : ∀ z : Sph n, |matrixPair A z z| ≤ M) (x : Amb n) :
    |matrixPair A x x| ≤ M * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, matrixPair]
  let z : Sph n := ⟨‖x‖⁻¹ • x, by
    simpa [Metric.mem_sphere, dist_zero_right] using normalize_vector x hx⟩
  have hz : ‖x‖ • (z : Amb n) = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  calc
    _ = ‖x‖ * ‖x‖ * |matrixPair A z z| := by
      conv_lhs => rw [← hz]
      rw [pair_smul_left, pair_smul_right, abs_mul, abs_mul,
        abs_of_nonneg (norm_nonneg x)]
      ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (h z) (sq_nonneg ‖x‖)]

private theorem pair_add_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y z : Amb n) :
    matrixPair A (x + y) z = matrixPair A x z + matrixPair A y z := by
  simp only [matrixPair, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

private theorem pair_add_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y z : Amb n) :
    matrixPair A x (y + z) = matrixPair A x y + matrixPair A x z := by
  simp only [matrixPair, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem pair_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) (x y : Amb n) :
    matrixPair A x y = matrixPair A y x := by
  unfold matrixPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  rw [hij]
  ring

private theorem pair_sub_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y z : Amb n) :
    matrixPair A (x - y) z = matrixPair A x z - matrixPair A y z := by
  simp only [matrixPair, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem pair_sub_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y z : Amb n) :
    matrixPair A x (y - z) = matrixPair A x y - matrixPair A x z := by
  simp only [matrixPair, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Polarization bounds the bilinear form on two unit vectors. -/
private theorem pair_unit_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : Sph n, |matrixPair A z z| ≤ M)
    (x y : Amb n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |matrixPair A x y| ≤ 2 * M := by
  have he : 4 * matrixPair A x y =
      matrixPair A (x+y) (x+y) - matrixPair A (x-y) (x-y) := by
    rw [pair_add_left, pair_sub_left]
    simp only [pair_add_right, pair_sub_right]
    rw [pair_symm A hA y x]
    ring
  have hplus : ‖x+y‖ ≤ 2 := by simpa [hx, hy, one_add_one_eq_two] using norm_add_le x y
  have hminus : ‖x-y‖ ≤ 2 := by simpa [hx, hy, one_add_one_eq_two] using norm_sub_le x y
  have hp := matrixPair_diag_bound A h (x+y)
  have hm := matrixPair_diag_bound A h (x-y)
  have hb : |matrixPair A (x+y) (x+y) - matrixPair A (x-y) (x-y)| ≤
      |matrixPair A (x+y) (x+y)| + |matrixPair A (x-y) (x-y)| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (matrixPair A (x+y) (x+y)) (-matrixPair A (x-y) (x-y))
  rw [← he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at hb
  have hp' : M * ‖x+y‖ ^ 2 ≤ 4 * M := by
    rw [mul_comm 4 M]
    apply mul_le_mul_of_nonneg_left _ hM
    nlinarith [norm_nonneg (x+y)]
  have hm' : M * ‖x-y‖ ^ 2 ≤ 4 * M := by
    rw [mul_comm 4 M]
    apply mul_le_mul_of_nonneg_left _ hM
    nlinarith [norm_nonneg (x-y)]
  linarith

/-- The bilinear form is bounded in terms of its diagonal bound on the sphere. -/
theorem matrixPair_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : Sph n, |matrixPair A z z| ≤ M) (x y : Amb n) :
    |matrixPair A x y| ≤ 2 * M * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx, matrixPair]
  by_cases hy : y = 0
  · simp [hy, matrixPair]
  let u := ‖x‖⁻¹ • x
  let v := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := normalize_vector x hx
  have hv : ‖v‖ = 1 := normalize_vector y hy
  have hxu : ‖x‖ • u = x := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hyv : ‖y‖ • v = y := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  calc
    _ = ‖x‖ * (‖y‖ * |matrixPair A u v|) := by
      conv_lhs => rw [← hxu, ← hyv]
      rw [pair_smul_left, pair_smul_right, abs_mul, abs_mul,
        abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)]
    _ ≤ _ := by
      calc
        _ ≤ ‖x‖ * (‖y‖ * (2*M)) := by gcongr; exact pair_unit_bound A hA hM h u v hu hv
        _ = _ := by ring

/-- The quadratic form is Lipschitz on the unit sphere. -/
theorem matrixPair_diag_lipschitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : Sph n, |matrixPair A z z| ≤ M) (x y : Sph n) :
    |matrixPair A x x - matrixPair A y y| ≤ 4 * M * dist x y := by
  have he : matrixPair A x x - matrixPair A y y =
      matrixPair A ((x : Amb n) - y) ((x : Amb n) + y) := by
    rw [pair_sub_left, pair_add_right, pair_add_right, pair_symm A hA (y : Amb n) x]
    ring
  rw [he]
  refine (matrixPair_bound A hA hM h _ _).trans ?_
  have hn : ‖(x : Amb n) + y‖ ≤ 2 := by simpa [one_add_one_eq_two] using norm_add_le (x : Amb n) y
  change _ ≤ 4 * M * dist (x : Amb n) (y : Amb n)
  rw [dist_eq_norm]
  calc
    _ ≤ 2 * M * ‖(x : Amb n) - y‖ * 2 := by gcongr
    _ = _ := by ring

end SigmaModel.MoveCaps
