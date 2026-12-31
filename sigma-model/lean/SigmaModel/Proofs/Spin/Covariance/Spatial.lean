module

public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Defs.Spin.Window

/-!
# Spatial convolution of the covariance error weights

The convolution at L3712–L3715 retains two inverse powers of the
distance between the test centres.
-/

public section

namespace SigmaModel.SpinCovarianceProof

/-- A weighted convolution estimate from triangle inequality and a
uniform bound on one weighted row. The slower factor need not be summable. -/
theorem convolution_inverse_square {G : Type} [Fintype G] (d : G → G → ℝ)
    (hn : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (K : G → G → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (C : ℝ) (hC : ∀ y, ∑ v, (1 + d v y) ^ 2 * K v y ≤ C)
    (x y : G) :
    (∑ v, (1 + d x v)⁻¹ ^ 2 * K v y) ≤ C / (1 + d x y) ^ 2 := by
  have hd₀ : 0 < 1 + d x y := by linarith [hn x y]
  have hd : 0 < (1 + d x y) ^ 2 := pow_pos hd₀ _
  apply (le_div_iff₀ hd).2
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun v _ => ?_).trans (hC y)
  have htri : 1 + d x y ≤ (1 + d x v) * (1 + d v y) := by
    nlinarith only [ht x v y, mul_nonneg (hn x v) (hn v y)]
  have hsq := pow_le_pow_left₀ hd₀.le htri 2
  calc
    _ = K v y * ((1 + d x v)⁻¹ ^ 2 * (1 + d x y) ^ 2) := by ring
    _ ≤ K v y * ((1 + d x v)⁻¹ ^ 2 * ((1 + d x v) * (1 + d v y)) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (hK v y)
    _ = _ := by
      have hz : 1 + d x v ≠ 0 := by linarith [hn x v]
      field_simp

/-- Uniform summability of the covariance profile with two extra powers. -/
theorem weighted_decay_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G]
      (T : Periods G) (y : G),
      ∑ v, (1 + T.dist v y) ^ 2 * spinDecay (T.dist v y) ≤ C := by
  let C := 1 + 2^8 * (4 * ∑' r : ℕ, (1 + (r : ℝ)) ^ (-7 : ℝ))
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro G _ _ T y
  obtain ⟨_, hsum⟩ := Tools.sum_poly_graphDist (p := -8) (by norm_num) T y
  rw [tsum_fintype] at hsum
  calc
    _ ≤ ∑ v, 2^8 * (1 + (T.graphDist y v : ℝ)) ^ (-8 : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      rw [Tools.dist_symm T v y]
      have hd := Tools.dist_nonneg T y v
      have h := Tools.graphDist_le_two_dist T y v
      have he : (1 + T.dist y v) ^ 2 * spinDecay (T.dist y v) =
          (1 + T.dist y v) ^ (-8 : ℝ) := by
        unfold spinDecay
        rw [Real.rpow_neg (by positivity)]
        have hn : 1 + T.dist y v ≠ 0 := by positivity
        norm_num
        field_simp
      rw [he]
      calc
        _ ≤ ((1 + (T.graphDist y v : ℝ)) / 2) ^ (-8 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        _ = _ := by
          rw [Real.div_rpow (by positivity) (by norm_num),
            Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
            show (2 : ℝ) ^ (8 : ℝ) = 2^8 by norm_num, div_inv_eq_mul, mul_comm]
    _ ≤ C := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (2 : ℝ)^8)
      dsimp [C]
      norm_num at h ⊢
      linarith

/-- Exponential covariance decay for two rows whose absolute masses have
exponential weights about their own centres. -/
theorem finite_mixed_row_decay {G : Type} [Fintype G]
    (d : G → G → ℝ) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hsy : ∀ x y, d x y = d y x) (o o' : G) (a K B : ℝ)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (C : G → G → ℝ) (p q : G → ℝ)
    (hC : ∀ x y, |C x y| ≤ K * Real.exp (-a * d x y))
    (hp : ∑ x, |p x| * Real.exp (a * d o x) ≤ B)
    (hq : ∑ y, |q y| * Real.exp (a * d o' y) ≤ B) :
    |∑ x, ∑ y, p x * C x y * q y| ≤ K * B^2 * Real.exp (-a * d o o') := by
  have hpt (x y : G) : -a * d x y ≤
      -a * d o o' + a * d o x + a * d o' y := by
    have h := (ht o x o').trans (add_le_add_right (ht x y o') (d o x))
    -- The two triangle inequalities are combined in the same order.

    rw [hsy y o'] at h
    nlinarith only [mul_le_mul_of_nonneg_left h ha]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, ∑ y, |p x * C x y * q y| :=
      Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, K * Real.exp (-a * d o o') *
        (|p x| * Real.exp (a * d o x)) * (|q y| * Real.exp (a * d o' y)) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_mul]
      have h := (hC x y).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hpt x y)) hK)
      calc
        _ ≤ |p x| * (K * Real.exp (-a * d o o' + a * d o x + a * d o' y)) * |q y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
    _ = K * Real.exp (-a * d o o') *
        (∑ x, |p x| * Real.exp (a * d o x)) * (∑ y, |q y| * Real.exp (a * d o' y)) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ K * B^2 * Real.exp (-a * d o o') := by
      rw [pow_two, show K * (B * B) * Real.exp (-a * d o o') =
        K * Real.exp (-a * d o o') * B * B by ring]
      gcongr

end SigmaModel.SpinCovarianceProof
