module

public import Phi44.Proofs.S1314.Cubic.SourceLocalization
public import Phi44.Proofs.S1314.Cubic.ScoreDerivatives
import Phi44.Proofs.S7.Coercive.Geometry

/-!
# Profile bounds for the differentiated quartic

The four factors of the fine-to-coarse profile pay for the fine
summation. For the third derivative the free field leg is absorbed
by the exponential growth factor in the bracket at line 4812.
-/

open Matrix Finset Real
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N s : ℕ} [NeZero N] [NeZero s]

private theorem anchored_exp4 {c P : ℝ} (hc : 0 < c) (hP : 0 ≤ P)
    (J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ)
    (hJ : ∀ x y, |J x y| ≤ P / (s : ℝ) * exp (-c * torusDist x (scaleSite s y) / (s : ℝ)))
    (i j k l : TorusSite N) :
    (∑ x, |J x i * J x j * J x k * J x l|) ≤
      P ^ 4 * (2 * (1 + 8 / c)) ^ 4 *
        exp (-(c / 16) * (torusDist i j + torusDist i k + torusDist i l)) := by
  let d (x : TorusSite (s * N)) (a : TorusSite N) := torusDist x (scaleSite s a) / (s : ℝ)
  let A := torusDist i j + torusDist i k + torusDist i l
  let B := (P / (s : ℝ)) ^ 4 * exp (-(c / 16) * A)
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hd (x : TorusSite (s * N)) (y z : TorusSite N) : torusDist y z ≤ 2 * (d x y + d x z) := by
    have hi := cubic_scale_dist_lower (s := s) y z
    have ht := coercive_dist_triangle (scaleSite s y) x (scaleSite s z)
    rw [coercive_dist_comm (scaleSite s y) x] at ht
    dsimp [d]
    rw [← add_div, ← mul_div_assoc, le_div_iff₀ hs]
    linarith only [hi, ht]
  have hnon (x : TorusSite (s * N)) (y : TorusSite N) : 0 ≤ d x y :=
    div_nonneg (coercive_dist_nonneg _ _) hs.le
  have ht (x : TorusSite (s * N)) :
      |J x i * J x j * J x k * J x l| ≤ B * exp (-(c / (2 * s)) * torusDist (scaleSite s i) x) := by
    have h (y : TorusSite N) : |J x y| ≤ P / (s : ℝ) * exp (-c * d x y) := by
      simpa only [d, mul_div_assoc] using hJ x y
    rw [abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ (P / (s : ℝ) * exp (-c * d x i)) * (P / (s : ℝ) * exp (-c * d x j)) *
        (P / (s : ℝ) * exp (-c * d x k)) * (P / (s : ℝ) * exp (-c * d x l)) := by
        gcongr <;> apply h
      _ = (P / (s : ℝ)) ^ 4 * exp (-c * (d x i + d x j + d x k + d x l)) := by
        simp only [mul_add, exp_add]
        ring
      _ ≤ _ := by
        dsimp only [B]
        rw [mul_assoc, ← exp_add, coercive_dist_comm (scaleSite s i) x,
          show -(c / (2 * (s : ℝ))) * torusDist x (scaleSite s i) = -(c / 2) * d x i by dsimp [d]; ring]
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        have hA : A ≤ 6 * d x i + 2 * d x j + 2 * d x k + 2 * d x l := by
          dsimp [A]
          linarith only [hd x i j, hd x i k, hd x i l]
        nlinarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ c / 16 by positivity),
          mul_nonneg hc.le (hnon x i), mul_nonneg hc.le (hnon x j),
          mul_nonneg hc.le (hnon x k), mul_nonneg hc.le (hnon x l)]
  refine (sum_le_sum fun x _ => ht x).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (cubic_fine_exp_mass hc (scaleSite s i)) (by dsimp [B]; positivity)).trans_eq ?_
  dsimp only [B, A]
  field_simp [hs.ne']

private theorem local_env_lower {r : ℝ} (xs : Fin 3 → TorusSite N) (i : TorusSite N) (φ : TorusField N) :
    exp (-r * ∑ a, torusDist i (xs a)) * (∑ z, exp (-r * torusDist i z + |φ z|)) ≤ envGrowth r 1 xs φ := by
  unfold envGrowth
  simpa only [Pi.one_apply, one_mul] using single_le_sum
    (f := fun x => exp (-r * ∑ a, torusDist x (xs a)) * ∑ z, exp (-r * torusDist x z + |φ z|))
    (fun x _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)) (mem_univ i)

/-- The three anchored profile legs with a free field leg are bounded
by the three-index growth bracket. The fourth profile leg gives the
four-index bracket with no free field required. -/
public theorem cubic_quartic_profile_bounds {c P : ℝ} (hc : 0 < c) (hP : 0 ≤ P)
    (J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ)
    (hJ : ∀ x y, |J x y| ≤ P / (s : ℝ) * exp (-c * torusDist x (scaleSite s y) / (s : ℝ)))
    (i j k l : TorusSite N) (φ : TorusField N) :
    |∑ x, J x i * J x j * J x k * (J *ᵥ φ) x| ≤
      (P ^ 4 * (2 * (1 + 8 / c)) ^ 4) * envGrowth (c / 16) 1 ![i, j, k] φ ∧
    |∑ x, J x i * J x j * J x k * J x l| ≤
      (P ^ 4 * (2 * (1 + 8 / c)) ^ 4) * envGrowth (c / 16) 1 ![i, j, k, l] φ := by
  let r := c / 16
  let B := P ^ 4 * (2 * (1 + 8 / c)) ^ 4
  let A := torusDist i j + torusDist i k
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hi : torusDist i i = 0 := coercive_dist_self i
  constructor
  · have hs (x : TorusSite (s * N)) :
        J x i * J x j * J x k * (J *ᵥ φ) x = ∑ z, (J x i * J x j * J x k * J x z) * φ z := by
      simp only [Matrix.mulVec, dotProduct, mul_sum, mul_assoc]
    simp_rw [hs]
    rw [sum_comm]
    simp only [← sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht (z : TorusSite N) :
        |(∑ x, J x i * J x j * J x k * J x z) * φ z| ≤
          B * exp (-r * A) * exp (-r * torusDist i z + |φ z|) := by
      rw [abs_mul]
      have h := (abs_sum_le_sum_abs _ _).trans (anchored_exp4 hc hP J hJ i j k z)
      have hf : |φ z| ≤ exp |φ z| :=
        (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num)).trans (add_one_le_exp _)
      refine (mul_le_mul h hf (abs_nonneg _) (mul_nonneg hB (exp_nonneg _))).trans_eq ?_
      change B * exp (-r * (A + torusDist i z)) * exp |φ z| = _
      rw [mul_add, exp_add, exp_add]
      ring
    refine (sum_le_sum fun z _ => ht z).trans ?_
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, hi, zero_add, add_zero, A] using
        local_env_lower (r := r) ![i, j, k] i φ) hB
  · refine (abs_sum_le_sum_abs _ _).trans ((anchored_exp4 hc hP J hJ i j k l).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hB
    have henv := single_le_sum (f := fun x : TorusSite N =>
        exp (-r * ∑ a : Fin 4, torusDist x (![i, j, k, l] a)) *
          ∑ z, exp (-r * torusDist x z + |φ z|))
      (fun x _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)) (mem_univ i)
    have hi' : 1 ≤ ∑ z, exp (-r * torusDist i z + |φ z|) := by
      have hh := single_le_sum (f := fun z => exp (-r * torusDist i z + |φ z|))
        (fun _ _ => exp_nonneg _) (mem_univ i)
      rw [← exp_zero]
      refine (exp_le_exp.mpr ?_).trans hh
      simp only [hi, mul_zero, zero_add]
      exact abs_nonneg _
    have hl := le_mul_of_one_le_right (exp_nonneg (-r * (A + torusDist i l))) hi'
    refine hl.trans ?_
    simpa only [envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      hi, zero_add, add_zero, A, add_assoc] using henv

end Phi44.Proofs
