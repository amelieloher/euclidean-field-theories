module

public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted quartic rows and summable envelopes (paper lines 3658 and 3664). -/

open Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {ρ : ℝ} {F G : (Fin 4 → TorusSite N) → ℝ}

private noncomputable def qdiffRow (ρ : ℝ) (F : (Fin 4 → TorusSite N) → ℝ)
    (x : TorusSite N) : ℝ :=
  ∑ y, ∑ z, ∑ w, exp (ρ * (torusDist x y + torusDist x z + torusDist x w) / 4) * |F ![x, y, z, w]|

private theorem qdiff_row_le (x : TorusSite N) : qdiffRow ρ F x ≤ norm4 ρ F :=
  le_ciSup (Set.finite_range _).bddAbove x

/-- The factor in the quartic row norm, written without a distinguished
representation of the final three positions. -/
@[expose] public noncomputable def qdiffWeight (ρ : ℝ) (xs : Fin 4 → TorusSite N) : ℝ :=
  exp (ρ * (∑ j : Fin 3, torusDist (xs 0) (xs j.succ)) / 4)

private theorem qdiff_sum_cons {X : Type*} [Fintype X] {k : ℕ} (f : (Fin (k + 1) → X) → ℝ) :
    ∑ u, f u = ∑ x : X, ∑ xs : Fin k → X, f (Fin.cons x xs) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => X)).sum_comp, Fintype.sum_prod_type]
  rfl

public theorem qdiff_norm_eq (ρ : ℝ) (F : (Fin 4 → TorusSite N) → ℝ) :
    norm4 ρ F = ⨆ x : TorusSite N,
      ∑ xs : Fin 3 → TorusSite N, qdiffWeight ρ (Fin.cons x xs) * |F (Fin.cons x xs)| := by
  unfold norm4
  congr 1
  funext x
  rw [qdiff_sum_cons (k := 2)]
  congr 1
  funext y
  rw [qdiff_sum_cons (k := 1)]
  congr 1
  funext z
  rw [qdiff_sum_cons (k := 0)]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_unique]
  simp only [qdiffWeight, Fin.sum_univ_three, Fin.cons_zero, Fin.cons_succ]
  congr 3

public theorem qdiff_norm_nonneg : 0 ≤ norm4 ρ F :=
  (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (exp_nonneg _) (abs_nonneg _)).trans (qdiff_row_le (0 : TorusSite N))

public theorem qdiff_norm_triangle : norm4 ρ (fun xs => F xs + G xs) ≤ norm4 ρ F + norm4 ρ G := by
  apply ciSup_le
  intro x
  refine le_trans ?_ (add_le_add (qdiff_row_le (F := F) (ρ := ρ) x) (qdiff_row_le (F := G) (ρ := ρ) x))
  simp only [qdiffRow, ← sum_add_distrib, ← mul_add]
  exact sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (abs_add_le ..) (exp_nonneg _)

public theorem qdiff_norm_mul (a : ℝ) : norm4 ρ (fun xs => a * F xs) ≤ |a| * norm4 ρ F := by
  apply ciSup_le
  intro x
  have hx := mul_le_mul_of_nonneg_left (qdiff_row_le (F := F) (ρ := ρ) x) (abs_nonneg a)
  simpa only [qdiffRow, mul_sum, abs_mul, mul_left_comm] using hx

public theorem qdiff_norm_mono (h : ∀ xs, |F xs| ≤ |G xs|) : norm4 ρ F ≤ norm4 ρ G := by
  apply ciSup_le
  intro x
  refine le_trans ?_ (qdiff_row_le (F := G) (ρ := ρ) x)
  exact sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (h _) (exp_nonneg _)

public theorem qdiff_total_le_norm (hρ : 0 ≤ ρ) : |tensorTotal F| ≤ norm4 ρ F := by
  rw [qdiff_norm_eq]
  have hw (xs : Fin 4 → TorusSite N) : 1 ≤ qdiffWeight ρ xs := by
    unfold qdiffWeight
    exact one_le_exp_iff.mpr (div_nonneg (mul_nonneg hρ
      (sum_nonneg fun _ _ => coercive_dist_nonneg _ _)) (by norm_num))
  have hrow := le_ciSup (f := fun x : TorusSite N =>
      ∑ xs : Fin 3 → TorusSite N, qdiffWeight ρ (Fin.cons x xs) * |F (Fin.cons x xs)|)
        (Set.finite_range _).bddAbove 0
  exact ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun xs _ =>
    le_mul_of_one_le_left (abs_nonneg _) (hw _))).trans hrow

public theorem qdiff_norm_neg : norm4 ρ (fun xs => -F xs) ≤ norm4 ρ F :=
  qdiff_norm_mono fun xs => (abs_neg (F xs)).le

/-- The coefficient of any one distance to the envelope center in the row
weight is at most (3/4). The remaining rate suffices to sum all four sites. -/
public theorem qdiff_norm_env {A : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hF : ∀ xs, |F xs| ≤ A * env ρ 1 xs) :
    norm4 ρ F ≤ A * convexExpMass (ρ / 4) ^ 4 := by
  let K (u v : TorusSite N) := exp (-(ρ / 4) * torusDist u v)
  have hK (u : TorusSite N) : ∑ v, K u v ≤ convexExpMass (ρ / 4) :=
    convex_sum_exp _ (by positivity) _
  apply ciSup_le
  intro x
  have hpoint (y z w : TorusSite N) :
      exp (ρ * (torusDist x y + torusDist x z + torusDist x w) / 4) * |F ![x,y,z,w]| ≤
        A * ∑ u, K u x * K u y * K u z * K u w := by
    refine (mul_le_mul_of_nonneg_left (hF _) (exp_nonneg _)).trans ?_
    simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hA
    dsimp only [K]
    simp only [← exp_add]
    apply exp_le_exp.mpr
    have d₁ := coercive_dist_triangle x u y
    have d₂ := coercive_dist_triangle x u z
    have d₃ := coercive_dist_triangle x u w
    rw [torusDist_comm x u] at d₁ d₂ d₃
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add d₁ d₂) d₃) hρ.le,
      mul_nonneg hρ.le (coercive_dist_nonneg u y), mul_nonneg hρ.le (coercive_dist_nonneg u z),
      mul_nonneg hρ.le (coercive_dist_nonneg u w)]
  calc
    _ ≤ ∑ y, ∑ z, ∑ w, A * ∑ u, K u x * K u y * K u z * K u w :=
      sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ => hpoint y z w
    _ = A * ∑ u, K u x * (∑ y, K u y) ^ 3 := by
      simp only [← mul_sum]
      congr 1
      calc
        (∑ y, ∑ z, ∑ w, ∑ u, K u x * K u y * K u z * K u w) =
            ∑ y, ∑ z, ∑ u, ∑ w, K u x * K u y * K u z * K u w :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ y, ∑ u, ∑ z, ∑ w, K u x * K u y * K u z * K u w :=
          sum_congr rfl fun _ _ => sum_comm
        _ = ∑ u, ∑ y, ∑ z, ∑ w, K u x * K u y * K u z * K u w := sum_comm
        _ = _ := by
          refine sum_congr rfl fun u _ => ?_
          rw [pow_succ, pow_two]
          simp only [sum_mul, mul_sum, mul_assoc]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ A * convexExpMass (ρ / 4) ^ 4 := by
      refine mul_le_mul_of_nonneg_left ?_ hA
      calc
        _ ≤ ∑ u, K u x * convexExpMass (ρ / 4) ^ 3 :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sum_nonneg fun _ _ => exp_nonneg _) (hK u) 3) (exp_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul, show convexExpMass (ρ / 4) ^ 4 =
            convexExpMass (ρ / 4) * convexExpMass (ρ / 4) ^ 3 by ring]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (convexExpMass_pos (by positivity : 0 < ρ / 4)).le _)
          simpa only [K, torusDist_comm] using hK x

end Phi44.Proofs
