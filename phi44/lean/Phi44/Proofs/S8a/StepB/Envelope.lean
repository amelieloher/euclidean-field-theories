module

public import Phi44.Defs.S8a.Tensor
public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Capacity.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the quartic envelope (paper line 2082) -/

open Finset Matrix Real

namespace Phi44.Proofs.StepB

variable {N : ℕ} [NeZero N] {ρ D : ℝ}

public theorem envelope_nonneg {k : ℕ} (xs : Fin k → TorusSite N) :
    0 ≤ env ρ 1 xs :=
  sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul, exp_nonneg]

public theorem envelope_mono {σ : ℝ} (h : ρ ≤ σ) {k : ℕ} (xs : Fin k → TorusSite N) :
    env σ 1 xs ≤ env ρ 1 xs := by
  apply sum_le_sum
  intro x _
  simp only [Pi.one_apply, one_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h)
    (sum_nonneg fun _ _ => sqrt_nonneg _))

private theorem sum_envelope (hρ : 0 < ρ) (x₁ : TorusSite N) :
    ∑ x₂, ∑ x₃, ∑ x₄, env ρ 1 ![x₁, x₂, x₃, x₄] ≤ convexExpMass ρ ^ 4 := by
  let w (x y : TorusSite N) := exp (-ρ * torusDist x y)
  have he (x₂ x₃ x₄ : TorusSite N) :
      env ρ 1 ![x₁, x₂, x₃, x₄] = ∑ z, w z x₁ * (w z x₂ * (w z x₃ * w z x₄)) := by
    rw [show env ρ 1 ![x₁, x₂, x₃, x₄] =
      ∑ z, exp (-ρ * (torusDist z x₁ + torusDist z x₂ + torusDist z x₃ + torusDist z x₄)) by
        simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_four]
        rfl]
    simp only [mul_add, exp_add, w, mul_assoc]
  simp only [he]
  conv_lhs =>
    arg 2
    intro x₂
    arg 2
    intro x₃
    rw [sum_comm]
  conv_lhs =>
    arg 2
    intro x₂
    rw [sum_comm]
  rw [sum_comm]
  calc
    _ = ∑ z, w z x₁ * (∑ y, w z y) ^ 3 := by
      refine sum_congr rfl fun z _ => ?_
      simp only [← mul_sum, ← sum_mul]
      ring
    _ ≤ ∑ z, w z x₁ * convexExpMass ρ ^ 3 :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => exp_nonneg _) (convex_sum_exp ρ hρ z) 3)
        (exp_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, show convexExpMass ρ ^ 4 = convexExpMass ρ * convexExpMass ρ ^ 3 by ring, show (∑ z, w z x₁) = ∑ z, w x₁ z by
        apply sum_congr rfl
        intro z _
        simp only [w, torusDist_comm z x₁]]
      exact mul_le_mul_of_nonneg_right (convex_sum_exp ρ hρ x₁) (pow_nonneg (convexExpMass_pos hρ).le _)

public theorem total_le_envelope (hρ : 0 < ρ) {F : (Fin 4 → TorusSite N) → ℝ}
    (hF : ∀ xs, |F xs| ≤ D * env ρ 1 xs) (hD : 0 ≤ D) :
    |tensorTotal F| ≤ D * convexExpMass ρ ^ 4 := by
  unfold tensorTotal
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun xs _ => hF (Fin.cons 0 xs)).trans ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hD
  have he (y : Fin 3 → TorusSite N) :
      env ρ 1 (Fin.cons 0 y) = ∑ x, exp (-ρ * torusDist x 0) *
        exp (-ρ * ∑ i, torusDist x (y i)) := by
    unfold env
    simp only [Pi.one_apply, one_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, mul_add, exp_add]
  simp only [he]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hh (x : TorusSite N) :
      ∑ y : Fin 3 → TorusSite N, exp (-ρ * ∑ i, torusDist x (y i)) ≤ convexExpMass ρ ^ 3 := by
    simp only [mul_sum, exp_sum] 
    rw [← Fintype.prod_sum (f := fun (_ : Fin 3) (y : TorusSite N) => exp (-ρ * torusDist x y)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => exp_nonneg _) (convex_sum_exp ρ hρ x) _
  calc
    _ ≤ ∑ x : TorusSite N, exp (-ρ * torusDist x 0) * convexExpMass ρ ^ 3 :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (exp_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, show convexExpMass ρ ^ 4 = convexExpMass ρ * convexExpMass ρ ^ 3 by ring]
      apply mul_le_mul_of_nonneg_right _ ((convexExpMass_pos hρ).le |> fun hh => pow_nonneg hh _)
      simpa only [torusDist_comm _ (0 : TorusSite N)] using convex_sum_exp ρ hρ (0 : TorusSite N)


public theorem norm_le_envelope (hρ : 0 < ρ) {F : (Fin 4 → TorusSite N) → ℝ}
    (hF : ∀ xs, |F xs| ≤ D * env ρ 1 xs) (hD : 0 ≤ D) :
    norm4 ρ F ≤ D * convexExpMass (ρ / 4) ^ 4 := by
  unfold norm4
  apply ciSup_le
  intro x₁
  calc
    _ ≤ ∑ x₂, ∑ x₃, ∑ x₄, D * env (ρ / 4) 1 ![x₁, x₂, x₃, x₄] := by
      refine sum_le_sum fun x₂ _ => sum_le_sum fun x₃ _ => sum_le_sum fun x₄ _ => ?_
      refine (mul_le_mul_of_nonneg_left (hF _) (exp_nonneg _)).trans ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hD
      simp only [env, Pi.one_apply, one_mul, mul_sum, ← exp_add, Fin.sum_univ_four]
      refine sum_le_sum fun z _ => exp_le_exp.mpr ?_
      change ρ * (torusDist x₁ x₂ + torusDist x₁ x₃ + torusDist x₁ x₄) / 4 +
        -ρ * (torusDist z x₁ + torusDist z x₂ + torusDist z x₃ + torusDist z x₄) ≤
        -(ρ / 4) * (torusDist z x₁ + torusDist z x₂ + torusDist z x₃ + torusDist z x₄)
      have ht (y : TorusSite N) := capacity_dist_triangle x₁ z y
      simp only [torusDist_comm x₁ z] at ht
      nlinarith only [mul_le_mul_of_nonneg_left (ht x₂) hρ.le,
        mul_le_mul_of_nonneg_left (ht x₃) hρ.le, mul_le_mul_of_nonneg_left (ht x₄) hρ.le,
        mul_nonneg hρ.le (show 0 ≤ torusDist z x₂ by exact sqrt_nonneg _),
        mul_nonneg hρ.le (show 0 ≤ torusDist z x₃ by exact sqrt_nonneg _),
        mul_nonneg hρ.le (show 0 ≤ torusDist z x₄ by exact sqrt_nonneg _)]
    _ ≤ D * convexExpMass (ρ / 4) ^ 4 := by
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_envelope (by positivity) x₁) hD

end Phi44.Proofs.StepB
