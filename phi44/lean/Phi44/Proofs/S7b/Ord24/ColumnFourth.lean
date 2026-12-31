module

public import Phi44.Defs.S7.Admissible
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The one-sided quartic bound under column contraction

The Hölder estimate preceding e.columns in paper lines 1497–1499
keeps two powers of the column for the weighted square bound.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs.Ord24

/-- A fourth power is bounded by the column squares weighted by the
fourth powers of the test field. The positive sequence `q` can be
taken as two thirds of the column's exponential decay in the exponent. -/
public theorem columnFourth {I : Type*} [Fintype I] (v q f : I → ℝ)
    (hq : ∀ i, 0 < q i) {A M : ℝ} (hM : ∑ i, q i ≤ M)
    (hv : ∀ i, v i ^ 2 ≤ A ^ 2 * q i ^ 3) :
    (∑ i, v i * f i) ^ 4 ≤ A ^ 2 * M ^ 3 * ∑ i, v i ^ 2 * f i ^ 4 := by
  let Q := ∑ i, q i
  have hQ : 0 ≤ Q := sum_nonneg fun i _ => (hq i).le
  let g := fun i => v i ^ 2 * f i ^ 2 / q i
  let u := fun i => v i ^ 4 * f i ^ 4 / q i ^ 3
  have hg (i : I) : 0 ≤ g i := by unfold g; positivity [hq i]
  have hu (i : I) : 0 ≤ u i := by unfold u; positivity [hq i]
  have h₁ : (∑ i, v i * f i) ^ 2 ≤ Q * ∑ i, g i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => (hq i).le) (fun i _ => hg i)
      (fun i _ => le_of_eq ?_)
    unfold g
    field_simp [(hq i).ne']
  have h₂ : (∑ i, g i) ^ 2 ≤ Q * ∑ i, u i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => (hq i).le) (fun i _ => hu i)
      (fun i _ => le_of_eq ?_)
    unfold g u
    field_simp [(hq i).ne']
  have h₃ : ∑ i, u i ≤ A ^ 2 * ∑ i, v i ^ 2 * f i ^ 4 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold u
    rw [div_le_iff₀ (pow_pos (hq i) _)]
    calc
      _ = v i ^ 2 * f i ^ 4 * v i ^ 2 := by ring
      _ ≤ v i ^ 2 * f i ^ 4 * (A ^ 2 * q i ^ 3) :=
        mul_le_mul_of_nonneg_left (hv i) (by positivity)
      _ = _ := by ring
  calc
    _ = ((∑ i, v i * f i) ^ 2) ^ 2 := by ring
    _ ≤ (Q * ∑ i, g i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = Q ^ 2 * (∑ i, g i) ^ 2 := mul_pow _ _ _
    _ ≤ Q ^ 2 * (Q * ∑ i, u i) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = Q ^ 3 * ∑ i, u i := by ring
    _ ≤ M ^ 3 * (A ^ 2 * ∑ i, v i ^ 2 * f i ^ 4) :=
      mul_le_mul (pow_le_pow_left₀ hQ hM _) h₃ (sum_nonneg fun i _ => hu i) (pow_nonneg (hQ.trans hM) _)
    _ = _ := by ring

/-- Apply the column squares estimate to the diagonal quartic form. -/
public theorem weightedColumnFourth {n N : ℕ} [NeZero n] [NeZero N]
    (J : Matrix (TorusSite n) (TorusSite N) ℝ)
    {w : TorusField n} (hw : ∀ x, 0 ≤ w x) (wbar f : TorusField N)
    {r R A C : ℝ}
    (hrow : ∀ x, (J *ᵥ f) x ^ 4 ≤ A * ∑ y, J x y ^ 2 * f y ^ 4)
    (hA : 0 ≤ A)
    (hcol : ∀ y, ∑ x, ∑ x', w x * Real.exp (-r * torusDist x x') * J x' y ^ 2 ≤ C * env R wbar ![y]) :
    ∑ x, ∑ x', w x * Real.exp (-r * torusDist x x') * (J *ᵥ f) x' ^ 4 ≤
      (A * C) * ∑ z, ∑ y, wbar z * Real.exp (-R * torusDist z y) * f y ^ 4 := by
  let a := fun x x' => w x * Real.exp (-r * torusDist x x')
  have ha (x x' : TorusSite n) : 0 ≤ a x x' := mul_nonneg (hw x) (Real.exp_nonneg _)
  have he (y : TorusSite N) : env R wbar ![y] = ∑ z, wbar z * Real.exp (-R * torusDist z y) := by
    simp only [env, Fin.sum_univ_one, Matrix.cons_val_zero]
  change ∑ x, ∑ x', a x x' * (J *ᵥ f) x' ^ 4 ≤ _
  calc
    _ ≤ ∑ x, ∑ x', a x x' * (A * ∑ y, J x' y ^ 2 * f y ^ 4) :=
      sum_le_sum fun x _ => sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hrow x') (ha x x')
    _ = A * ∑ y, (∑ x, ∑ x', a x x' * J x' y ^ 2) * f y ^ 4 := by
      simp_rw [mul_sum, sum_mul]
      calc
        _ = ∑ x, ∑ y, ∑ x', a x x' * (A * (J x' y ^ 2 * f y ^ 4)) :=
          sum_congr rfl fun x _ => sum_comm
        _ = _ := by
          rw [sum_comm]
          simp_rw [mul_sum]
          exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring
    _ ≤ A * ∑ y, (C * env R wbar ![y]) * f y ^ 4 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hcol y) (by positivity)) hA
    _ = _ := by
      simp_rw [he, mul_sum, sum_mul]
      rw [sum_comm]
      simp_rw [mul_sum]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring

end Phi44.Proofs.Ord24
