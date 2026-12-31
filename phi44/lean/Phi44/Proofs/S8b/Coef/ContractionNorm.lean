module

public import Phi44.Proofs.S8b.Coef.ProfileContraction
import Phi44.Proofs.S8b.Coef.ContractionDifference
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted norm of a change in the quartic contraction

The external distances in the estimated contraction are measured at the
mesh of the finer torus. Rescaling them gives the weight of the quartic
tensor norm in Proposition 8.12 (paper lines 2136–2138).
-/

open Matrix Real Finset

namespace Phi44.Proofs

private theorem coef_norm4_exponential {N : ℕ} [NeZero N] (ϱ a K : ℝ)
    (hϱ : 0 ≤ ϱ) (ha : 0 < a) (hr : ϱ / 4 ≤ a / 2) (hK : 0 ≤ K)
    (F : (Fin 4 → TorusSite N) → ℝ)
    (hF : ∀ a₀ a₁ a₂ a₃, |F ![a₀, a₁, a₂, a₃]| ≤
      K * exp (-a * (torusDist1 a₀ a₁ + torusDist1 a₀ a₂ + torusDist1 a₀ a₃))) :
    norm4 ϱ F ≤ K * (((2 * (1 - exp (-(a / 2)))⁻¹) ^ 4) ^ 3) := by
  let W := (2 * (1 - exp (-(a / 2)))⁻¹) ^ 4
  let g (x y : TorusSite N) := exp (-(a / 2) * torusDist1 x y)
  unfold norm4
  apply ciSup_le
  intro x
  have hh (y z w : TorusSite N) :
      exp (ϱ * (torusDist x y + torusDist x z + torusDist x w) / 4) * |F ![x, y, z, w]| ≤
        K * (g x y * g x z * g x w) := by
    let s := (torusDist1 x y : ℝ) + torusDist1 x z + torusDist1 x w
    let t := torusDist x y + torusDist x z + torusDist x w
    have hst : t ≤ s :=
      add_le_add (add_le_add (levels_dist_le_dist1 ..) (levels_dist_le_dist1 ..)) (levels_dist_le_dist1 ..)
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hex : exp (ϱ * t / 4) * exp (-a * s) ≤ g x y * g x z * g x w := by
      dsimp only [g]
      simp only [← exp_add]
      apply exp_le_exp.mpr
      dsimp only [s, t] at *
      nlinarith only [mul_le_mul_of_nonneg_left hst hϱ, mul_le_mul_of_nonneg_right hr hs]
    calc
      _ ≤ exp (ϱ * t / 4) * (K * exp (-a * s)) :=
        mul_le_mul_of_nonneg_left (hF x y z w) (exp_nonneg _)
      _ = K * (exp (ϱ * t / 4) * exp (-a * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hex hK
  calc
    _ ≤ ∑ y, ∑ z, ∑ w, K * (g x y * g x z * g x w) :=
      sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ => hh y z w
    _ = K * (∑ y, g x y) ^ 3 := by
      simp only [mul_assoc, ← mul_sum, ← sum_mul, pow_succ, pow_zero, one_mul]
    _ ≤ K * W ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => exp_nonneg _) (levels_sum_exp_dist1 _ (half_pos ha) x) _) hK

/-- A uniform perturbation bound for the factors of the two contractions
gives the corresponding bound in the norm of the step tensors. -/
public theorem coef_stepN_kernel_difference
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt)
    (b : ℕ) [NeZero b] (hb : Odd b) (N m m' : ℕ) [NeZero N] (ν t ν' t' : ℝ)
    (hν : 0 < ν) (ht : 0 < t) (hν' : 0 < ν') (ht' : 0 < t')
    {α U δ ϱ : ℝ} (hα : 0 < α) (hU : 0 ≤ U) (hδ : 0 ≤ δ)
    (hϱ : 0 ≤ ϱ) (hϱ' : 8 * ϱ ≤ α * b) :
    let P := quarticProfile b m (b * N) ν t
    let P' := quarticProfile b m' (b * N) ν' t'
    let J := refJ b m N ν t
    let J' := refJ b m' N ν' t'
    let G := refGamma b m N ν t
    let G' := refGamma b m' N ν' t'
    let C := (2 : ℝ) • refCov b m (b * N) ν t - G
    let C' := (2 : ℝ) • refCov b m' (b * N) ν' t' - G'
    let d (x y : TorusSite (b * N)) := (torusDist1 x y : ℝ)
    (∀ a r e f, |P ![a, r, e, f]| ≤ U * exp (-α * (d a r + d a e + d a f))) →
    (∀ a r e f, |P' ![a, r, e, f]| ≤ U * exp (-α * (d a r + d a e + d a f))) →
    (∀ a r e f, |(P - P') ![a, r, e, f]| ≤ δ * exp (-α * (d a r + d a e + d a f))) →
    (∀ z v, |J z v| ≤ U * exp (-α * d z (scaleSite b v))) →
    (∀ z v, |J' z v| ≤ U * exp (-α * d z (scaleSite b v))) →
    (∀ z v, |(J - J') z v| ≤ δ * exp (-α * d z (scaleSite b v))) →
    (∀ z z', |G z z'| ≤ U * exp (-α * d z z')) →
    (∀ z z', |G' z z'| ≤ U * exp (-α * d z z')) →
    (∀ z z', |(G - G') z z'| ≤ δ * exp (-α * d z z')) →
    (∀ z z', |C z z'| ≤ U) →
    (∀ z z', |(C - C') z z'| ≤ δ) →
    norm4 ϱ (fun xs => stepN b m N ν t xs - stepN b m' N ν' t' xs) ≤
      432 * U ^ 7 * δ * ((2 * (1 - exp (-(α / 2)))⁻¹) ^ 4) ^ 8 *
        ((2 * (1 - exp (-(α * b / 32)))⁻¹) ^ 4) ^ 3 := by
  intro P P' J J' G G' C C' d hP hP' hPd hJ hJ' hJd hG hG' hGd hC hCd
  let S := (2 * (1 - exp (-(α / 2)))⁻¹) ^ 4
  let a := α * (b : ℝ) / 16
  let K := 432 * U ^ 7 * δ * S ^ 8
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hw : ϱ / 4 ≤ a / 2 := by dsimp [a]; linarith
  refine (coef_norm4_exponential ϱ a K hϱ ha hw hK _ ?_).trans_eq ?_
  · intro a₀ a₁ a₂ a₃
    let xs : Fin 4 → TorusSite N := ![a₀, a₁, a₂, a₃]
    let T (σ : Equiv.Perm (Fin 4)) :=
      coef_quartic_contraction P J G C (xs (σ 0)) (xs (σ 1)) (xs (σ 2)) (xs (σ 3))
    let T' (σ : Equiv.Perm (Fin 4)) :=
      coef_quartic_contraction P' J' G' C' (xs (σ 0)) (xs (σ 1)) (xs (σ 2)) (xs (σ 3))
    have htσ (σ : Equiv.Perm (Fin 4)) :
        |T σ - T' σ| ≤ 8 * U ^ 7 * δ * S ^ 8 *
          exp (-a * (torusDist1 a₀ a₁ + torusDist1 a₀ a₂ + torusDist1 a₀ a₃)) := by
      have hh := coef_quartic_contraction_difference d (scaleSite b)
        (fun _ _ => Nat.cast_nonneg _) (fun x y => by dsimp [d]; rw [levels_dist1_symm x y])
        (fun x y z => by dsimp [d]; exact_mod_cast levels_dist1_triangle x y z)
        P P' J J' G G' C C' hα.le hs hU hδ
        (fun z => levels_sum_exp_dist1 _ (half_pos hα) z)
        hP hP' hPd hJ hJ' hJd hG hG' hGd hC hCd (fun i => xs (σ i)) (σ.symm 0)
      rw [σ.apply_symm_apply] at hh
      have he : ∑ i, d (scaleSite b (xs 0)) (scaleSite b (xs (σ i))) =
          (b : ℝ) * (torusDist1 a₀ a₁ + torusDist1 a₀ a₂ + torusDist1 a₀ a₃) := by
        rw [Equiv.sum_comp σ (fun i => d (scaleSite b (xs 0)) (scaleSite b (xs i))), Fin.sum_univ_four]
        simp only [d, xs, levels_dist1_scale, Nat.cast_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        have hself : torusDist1 a₀ a₀ = 0 := by simp [torusDist1, cdist]
        rw [hself]
        push_cast
        ring
      rw [he, show -(α / 16) * ((b : ℝ) * (torusDist1 a₀ a₁ + torusDist1 a₀ a₂ + torusDist1 a₀ a₃)) =
          -a * (torusDist1 a₀ a₁ + torusDist1 a₀ a₂ + torusDist1 a₀ a₃) by dsimp [a]; ring] at hh
      exact hh
    change |stepN b m N ν t xs - stepN b m' N ν' t' xs| ≤ _
    rw [coef_stepN_profiles hr hc b hb N m ν t hν ht, coef_stepN_profiles hr hc b hb N m' ν' t' hν' ht']
    change |-(9 / 4 : ℝ) * (∑ σ, T σ) - -(9 / 4 : ℝ) * ∑ σ, T' σ| ≤ _
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, show |-(9 / 4 : ℝ)| = 9 / 4 by norm_num]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => htσ σ))
      (by norm_num)).trans_eq ?_
    dsimp only [K]
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
    ring
  · have he : a / 2 = α * b / 32 := by dsimp [a]; ring
    simp only [he, K, S]

end Phi44.Proofs
