module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the curvature error in Step 4

The entrywise error in paper lines 1479–1483 is bounded as a form
by the diagonal weight and the negative weighted Laplacian.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs.Ord24

variable {N : ℕ} [NeZero N]

private theorem envelopePair {r : ℝ} (w : TorusField N) (x y : TorusSite N) :
    env r w ![x, y] = ∑ z, w z * Real.exp (-r * torusDist z x) * Real.exp (-r * torusDist z y) := by
  unfold env
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, Real.exp_add, mul_assoc]

private theorem envelopePair_nonneg {r : ℝ} {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (x y : TorusSite N) : 0 ≤ env r w ![x, y] := by
  rw [envelopePair]
  exact sum_nonneg fun z _ => by positivity [hw z]

private theorem diagonal_form (w f : TorusField N) :
    f ⬝ᵥ (diagonal w *ᵥ f) = ∑ x, w x * f x ^ 2 := by
  simp only [mulVec_diagonal, dotProduct]
  apply sum_congr rfl
  intro x _
  ring

/-- An entrywise two-index envelope controls the associated error form,
uniformly in the torus size. -/
public theorem curvatureErrorForm {ϱ η : ℝ} (hϱ : 0 < ϱ) (hη : 0 ≤ η)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (E : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hE : ∀ x y, |E x y| ≤ η * env ϱ w ![x, y]) (f : TorusField N) :
    let M := max 1 (convexExpMass ϱ)
    |f ⬝ᵥ (E *ᵥ f)| ≤ η * (2 * M ^ 2) *
      (f ⬝ᵥ (diagonal w *ᵥ f) - f ⬝ᵥ (weightedLaplacian ϱ w *ᵥ f)) := by
  let M := max 1 (convexExpMass ϱ)
  let a := fun x y : TorusSite N => Real.exp (-ϱ * torusDist x y)
  have hM : 1 ≤ M := le_max_left _ _
  have ha (x y : TorusSite N) : 0 ≤ a x y := Real.exp_nonneg _
  have hmass (x : TorusSite N) : ∑ y, a x y ≤ M :=
    (convex_sum_exp ϱ hϱ x).trans (le_max_right _ _)
  have hrow (x : TorusSite N) :
      (∑ y, a x y * |f y|) ^ 2 ≤ 2 * M ^ 2 * (f x ^ 2) + 2 * M ^ 2 * ∑ y, a x y * (f y - f x) ^ 2 := by
    have hc : (∑ y, a x y * |f y|) ^ 2 ≤ (∑ y, a x y) * ∑ y, a x y * f y ^ 2 := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => ha x y)
        (fun y _ => mul_nonneg (ha x y) (sq_nonneg _))
      intro y _
      rw [mul_pow, sq_abs]
      ring_nf
      exact le_rfl
    have hsplit : (∑ y, a x y * f y ^ 2) ≤ 2 * M * f x ^ 2 + 2 * ∑ y, a x y * (f y - f x) ^ 2 := by
      calc
        _ ≤ ∑ y, a x y * (2 * f x ^ 2 + 2 * (f y - f x) ^ 2) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (ha x y)
          nlinarith only [sq_nonneg (f y - 2 * f x)]
        _ = 2 * (∑ y, a x y) * f x ^ 2 + 2 * ∑ y, a x y * (f y - f x) ^ 2 := by
          simp_rw [mul_add, sum_add_distrib, mul_left_comm (a x _), ← mul_sum, ← sum_mul]
          ring
        _ ≤ _ := by gcongr; exact hmass x
    calc
      _ ≤ M * ∑ y, a x y * f y ^ 2 :=
        hc.trans (mul_le_mul_of_nonneg_right (hmass x) (sum_nonneg fun y _ => by positivity [ha x y]))
      _ ≤ M * (2 * M * f x ^ 2 + 2 * ∑ y, a x y * (f y - f x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsplit (zero_le_one.trans hM)
      _ ≤ _ := by
        have hMs : M ≤ M ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hM (zero_le_one.trans hM)]
        have hgrad : 0 ≤ ∑ y, a x y * (f y - f x) ^ 2 := sum_nonneg fun y _ => by positivity [ha x y]
        nlinarith only [mul_le_mul_of_nonneg_right hMs hgrad]
  change |f ⬝ᵥ (E *ᵥ f)| ≤ η * (2 * M ^ 2) * _
  calc
    _ ≤ ∑ x, ∑ y, |f x| * |E x y| * |f y| := by
      change |∑ x, f x * ∑ y, E x y * f y| ≤ _
      simp_rw [mul_sum, ← mul_assoc]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ ≤ ∑ x, ∑ y, |f x| * (η * env ϱ w ![x, y]) * |f y| := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      gcongr
      exact hE x y
    _ = η * ∑ z, w z * (∑ y, a z y * |f y|) ^ 2 := by
      let q := fun z x => a z x * |f x|
      have he (x y : TorusSite N) :
          |f x| * (η * env ϱ w ![x, y]) * |f y| = ∑ z, η * (w z * (q z x * q z y)) := by
        rw [envelopePair, mul_sum]
        simp_rw [mul_sum, sum_mul]
        apply sum_congr rfl
        intro z _
        unfold q a
        ring
      simp only [he]
      calc
        _ = ∑ x, ∑ z, ∑ y, η * (w z * (q z x * q z y)) :=
          sum_congr rfl fun x _ => sum_comm
        _ = ∑ z, ∑ x, ∑ y, η * (w z * (q z x * q z y)) := sum_comm
        _ = _ := by
          simp_rw [pow_two, ← mul_sum, ← sum_mul]
          rfl
    _ ≤ η * ∑ z, w z * (2 * M ^ 2 * f z ^ 2 + 2 * M ^ 2 * ∑ y, a z y * (f y - f z) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hrow z) (hw z)) hη
    _ = _ := by
      rw [diagonal_form, weightedLaplacian_form]
      simp_rw [show ∀ x y, (f y - f x) ^ 2 = (f x - f y) ^ 2 from fun x y => by ring]
      rw [← mul_assoc, sub_neg_eq_add, mul_add]
      simp_rw [mul_add, sum_add_distrib, mul_left_comm (w _) (2 * M ^ 2), ← mul_sum]
      have hg : (∑ x, w x * ∑ y, a x y * (f x - f y) ^ 2) =
          ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * (f x - f y) ^ 2 := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by unfold a; ring
      rw [hg]
      ring

/-- Adding a sufficiently small envelope error to the renewed form
preserves the original curvature bounds. -/
public theorem curvatureOfRenewal {ϱ η γ δ Λ : ℝ} (hϱ : 0 < ϱ) (hη : 0 ≤ η)
    (hΛ : 0 ≤ Λ) {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    {A E : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hLower : FormLE ((2 * γ) • diagonal w + (δ / 2) • weightedLaplacian ϱ w) A)
    (hUpper : ∀ x y, |A x y| ≤ Λ / 2 * env (2 * ϱ) w ![x, y])
    (hE : ∀ x y, |E x y| ≤ η * env ϱ w ![x, y])
    (hγ : η * (2 * (max 1 (convexExpMass ϱ)) ^ 2) ≤ γ)
    (hδ : η * (2 * (max 1 (convexExpMass ϱ)) ^ 2) ≤ δ / 2)
    (hηΛ : η ≤ Λ / 2) : CurvatureBounds γ δ Λ ϱ (A + E) w := by
  constructor
  · intro f
    have hD : 0 ≤ f ⬝ᵥ (diagonal w *ᵥ f) := by
      rw [diagonal_form]
      exact sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
    have hL : 0 ≤ -(f ⬝ᵥ (weightedLaplacian ϱ w *ᵥ f)) := by
      rw [weightedLaplacian_form, neg_neg]
      exact sum_nonneg fun x _ => sum_nonneg fun y _ => by positivity [hw x]
    have hbound := (neg_abs_le (f ⬝ᵥ (E *ᵥ f))).trans' (neg_le_neg (curvatureErrorForm hϱ hη hw E hE f))
    have hrenew := hLower f
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hrenew ⊢
    linarith only [hbound, hrenew, mul_le_mul_of_nonneg_right hγ hD, mul_le_mul_of_nonneg_right hδ hL]
  · intro x y
    have henv : env (2 * ϱ) w ![x, y] ≤ env ϱ w ![x, y] := by
      rw [envelopePair, envelopePair]
      refine sum_le_sum fun z _ => ?_
      have he (v : TorusSite N) :
          Real.exp (-(2 * ϱ) * torusDist z v) ≤ Real.exp (-ϱ * torusDist z v) := by
        have hn : 0 ≤ torusDist z v := by unfold torusDist; positivity
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hϱ]) hn)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (he x) (hw z)) (he y)
        (Real.exp_nonneg _) (mul_nonneg (hw z) (Real.exp_nonneg _))
    calc
      _ ≤ |A x y| + |E x y| := abs_add_le _ _
      _ ≤ Λ / 2 * env ϱ w ![x, y] + Λ / 2 * env ϱ w ![x, y] :=
        add_le_add ((hUpper x y).trans (mul_le_mul_of_nonneg_left henv (by positivity)))
          ((hE x y).trans (mul_le_mul_of_nonneg_right hηΛ (envelopePair_nonneg hw x y)))
      _ = _ := by ring

end Phi44.Proofs.Ord24
