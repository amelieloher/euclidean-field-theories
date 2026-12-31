module

public import Phi44.Defs.S7.Reference
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Weighted profile estimates for Proposition 7.2

An exponential bound on each conditional mean gives decay of the quartic profile.
Interpolation with a uniform entrywise difference bound then gives the weighted
estimate in paper line 787.
-/

public section

open scoped Matrix

namespace Phi44.Proofs

private theorem levels_profile_triangle {N s : ℕ} [NeZero N] [NeZero s]
    (x : TorusSite (s * N)) (y₀ y₁ y₂ y₃ : TorusSite N) :
    (s : ℝ) * (torusDist1 y₀ y₁ + torusDist1 y₀ y₂ + torusDist1 y₀ y₃) ≤
      3 * ((torusDist1 x (scaleSite s y₀) : ℝ) + torusDist1 x (scaleSite s y₁) +
        torusDist1 x (scaleSite s y₂) + torusDist1 x (scaleSite s y₃)) := by
  have h (y : TorusSite N) : (s : ℝ) * torusDist1 y₀ y ≤
      (torusDist1 x (scaleSite s y₀) : ℝ) + torusDist1 x (scaleSite s y) := by
    exact_mod_cast (show s * torusDist1 y₀ y ≤
        torusDist1 x (scaleSite s y₀) + torusDist1 x (scaleSite s y) by
      rw [← levels_dist1_scale, levels_dist1_symm x (scaleSite s y₀)]
      exact levels_dist1_triangle _ _ _)
  nlinarith only [h y₁, h y₂, h y₃,
    Nat.cast_nonneg (α := ℝ) (torusDist1 x (scaleSite s y₁)),
    Nat.cast_nonneg (α := ℝ) (torusDist1 x (scaleSite s y₂)),
    Nat.cast_nonneg (α := ℝ) (torusDist1 x (scaleSite s y₃))]

/-- At each level the profile decays in its three distances from its first index. -/
theorem levels_quarticProfile_decay {b : ℕ} [NeZero b] {N : ℕ} [NeZero N]
    (m : ℕ) (ν t a K : ℝ) (ha : 0 < a)
    (hJ : ∀ (x : TorusSite (b ^ m * N)) (y : TorusSite N),
      |condMean b 0 m N ν t x y| ≤
        K / (b : ℝ) ^ m * Real.exp (-a * torusDist1 x (scaleSite (b ^ m) y) / (b : ℝ) ^ m))
    (y₀ y₁ y₂ y₃ : TorusSite N) :
    |quarticProfile b m N ν t ![y₀, y₁, y₂, y₃]| ≤
      K ^ 4 * (2 * (1 + (a / 2)⁻¹)) ^ 4 *
        Real.exp (-(a / 6) * (torusDist1 y₀ y₁ + torusDist1 y₀ y₂ + torusDist1 y₀ y₃)) := by
  let s := (b : ℝ) ^ m
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hs : 1 ≤ s := one_le_pow₀ hb
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let d := (torusDist1 y₀ y₁ : ℝ) + torusDist1 y₀ y₂ + torusDist1 y₀ y₃
  let ys : Fin 4 → TorusSite N := ![y₀, y₁, y₂, y₃]
  let e (x : TorusSite (b ^ m * N)) (i : Fin 4) :=
    (torusDist1 x (scaleSite (b ^ m) (ys i)) : ℝ)
  let A := (K / s) ^ 4 * Real.exp (-(a / 6) * d)
  have hterm (x : TorusSite (b ^ m * N)) :
      |∏ i, condMean b 0 m N ν t x (ys i)| ≤ A * Real.exp (-(a / 2) * e x 0 / s) := by
    have htriangle : s * d ≤ 3 * ∑ i, e x i := by
      rw [Fin.sum_univ_four]
      simpa [s, d, e, ys, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
        using levels_profile_triangle (s := b ^ m) x y₀ y₁ y₂ y₃
    have hhead : e x 0 ≤ ∑ i, e x i :=
      Finset.single_le_sum (fun i _ => Nat.cast_nonneg (torusDist1 x (scaleSite (b ^ m) (ys i))))
        (Finset.mem_univ _)
    have hexponent : -a * (∑ i, e x i) / s ≤ -(a / 6) * d + -(a / 2) * e x 0 / s := by
      apply (div_le_iff₀ hs₀).mpr
      rw [add_mul, div_mul_cancel₀ _ hs₀.ne']
      nlinarith only [mul_le_mul_of_nonneg_left htriangle ha.le, mul_le_mul_of_nonneg_left hhead ha.le]
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hJ x (ys i))).trans ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
    dsimp [A]
    rw [mul_assoc ((K / s) ^ 4), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)
  have hsum : ∑ x : TorusSite (b ^ m * N), Real.exp (-(a / 2) * e x 0 / s) ≤
      (2 * (1 + (a / 2)⁻¹)) ^ 4 * s ^ 4 := by
    simp only [e, ys, Matrix.cons_val_zero, levels_dist1_symm _ (scaleSite _ y₀)]
    exact levels_sum_exp_dist1_mesh (a / 2) s (by positivity) hs (scaleSite _ y₀)
  unfold quarticProfile
  calc
    _ ≤ ∑ x : TorusSite (b ^ m * N), |∏ i, condMean b 0 m N ν t x (ys i)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ A * ∑ x : TorusSite (b ^ m * N), Real.exp (-(a / 2) * e x 0 / s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => hterm x)
    _ ≤ A * ((2 * (1 + (a / 2)⁻¹)) ^ 4 * s ^ 4) :=
      mul_le_mul_of_nonneg_left hsum (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; field_simp [hs₀.ne']; ring

private theorem levels_geometric_mean_bound {v A B : ℝ}
    (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B) (h₁ : v ≤ A ^ 2) (h₂ : v ≤ B ^ 2) :
    v ≤ A * B := by
  apply (sq_le_sq₀ hv (mul_nonneg hA hB)).mp
  rw [sq, mul_pow]
  exact mul_le_mul h₁ h₂ hv (sq_nonneg _)

/-- The weighted norm follows from a uniform difference estimate and separate
exponential bounds. The rate in the weighted norm is chosen before the torus. -/
theorem levels_norm4_interpolate {N : ℕ} [NeZero N] (a ϱ' K δ : ℝ)
    (ha : 0 < a) (hϱ₀ : 0 ≤ ϱ') (hϱ : ϱ' ≤ a) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (F : (Fin 4 → TorusSite N) → ℝ)
    (hflat : ∀ ys, |F ys| ≤ δ ^ 2)
    (hdecay : ∀ y₀ y₁ y₂ y₃, |F ![y₀, y₁, y₂, y₃]| ≤
      K ^ 2 * Real.exp (-(a * 4) * (torusDist1 y₀ y₁ + torusDist1 y₀ y₂ + torusDist1 y₀ y₃))) :
    norm4 ϱ' F ≤ δ * K * ((2 * (1 - Real.exp (-a))⁻¹) ^ 4) ^ 3 := by
  let B := (2 * (1 - Real.exp (-a))⁻¹) ^ 4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  unfold norm4
  apply ciSup_le
  intro y₀
  have hterm (y₁ y₂ y₃ : TorusSite N) :
      Real.exp (ϱ' * (torusDist y₀ y₁ + torusDist y₀ y₂ + torusDist y₀ y₃) / 4) *
          |F ![y₀, y₁, y₂, y₃]| ≤
        δ * K * (Real.exp (-a * torusDist1 y₀ y₁) * Real.exp (-a * torusDist1 y₀ y₂) *
          Real.exp (-a * torusDist1 y₀ y₃)) := by
    let d := (torusDist1 y₀ y₁ : ℝ) + torusDist1 y₀ y₂ + torusDist1 y₀ y₃
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hweight : torusDist y₀ y₁ + torusDist y₀ y₂ + torusDist y₀ y₃ ≤ d :=
      add_le_add (add_le_add (levels_dist_le_dist1 ..) (levels_dist_le_dist1 ..))
        (levels_dist_le_dist1 ..)
    have hentry : |F ![y₀, y₁, y₂, y₃]| ≤ δ * (K * Real.exp (-(a * 2) * d)) := by
      apply levels_geometric_mean_bound (abs_nonneg _) hδ (by positivity) (hflat _)
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      rw [show -(a * 2) * d + -(a * 2) * d = -(a * 4) * d by ring]
      exact hdecay y₀ y₁ y₂ y₃
    calc
      _ ≤ Real.exp (ϱ' * (torusDist y₀ y₁ + torusDist y₀ y₂ + torusDist y₀ y₃) / 4) *
          (δ * (K * Real.exp (-(a * 2) * d))) := by gcongr
      _ = δ * K * Real.exp
          (ϱ' * (torusDist y₀ y₁ + torusDist y₀ y₂ + torusDist y₀ y₃) / 4 + -(a * 2) * d) := by
        rw [Real.exp_add]
        ring
      _ ≤ δ * K * Real.exp (-a * d) := by
        gcongr
        linarith only [mul_le_mul_of_nonneg_left hweight hϱ₀, mul_le_mul_of_nonneg_right hϱ hd,
          mul_nonneg ha.le hd]
      _ = _ := by dsimp [d]; rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
  calc
    _ ≤ ∑ y₁ : TorusSite N, ∑ y₂ : TorusSite N, ∑ y₃ : TorusSite N,
        δ * K * (Real.exp (-a * torusDist1 y₀ y₁) * Real.exp (-a * torusDist1 y₀ y₂) *
          Real.exp (-a * torusDist1 y₀ y₃)) :=
      Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ =>
        Finset.sum_le_sum fun y₃ _ => hterm y₁ y₂ y₃
    _ = δ * K * (∑ y : TorusSite N, Real.exp (-a * torusDist1 y₀ y)) ^ 3 := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, pow_succ, pow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (levels_sum_exp_dist1 a ha y₀) _)
      (mul_nonneg hδ hK)

end Phi44.Proofs
