module

public import SigmaModel.Statements.Grad.Velocity

/-!
# Finite signed sums for GradVelocityMassPair
The absolute error budget and reindexing identities in P2:L3402–3411.
-/

public section

namespace SigmaModel.GradVelocityMassPair

open Compact Grad

/-- A signed sum with a weighted pointwise error absorbs the weighted absolute row bound. -/
theorem abs_weighted_sum_le {I : Type*} [Fintype I] (p a e h : I → ℝ) {C K : ℝ}
    (hC : 0 ≤ C) (he : ∀ i, |a i - e i| ≤ C * h i)
    (hp : ∑ i, |p i| * h i ≤ K) :
    |(∑ i, p i * a i) - ∑ i, p i * e i| ≤ C * K := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, C * (|p i| * h i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hp hC

/-- A product of two weighted rows has the product of their absolute bounds. -/
theorem abs_double_weighted_sum_le {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a e : I → J → ℝ) (h : I → ℝ) (k : J → ℝ) {C K H : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hk : ∀ i, 0 ≤ k i)
    (he : ∀ i j, |a i j - e i j| ≤ C * (h i * k j))
    (hp : ∑ i, |p i| * h i ≤ K) (hq : ∑ j, |q j| * k j ≤ H) :
    |(∑ i, ∑ j, p i * q j * a i j) - ∑ i, ∑ j, p i * q j * e i j| ≤ C * (K * H) := by
  let S := (Finset.univ : Finset I) ×ˢ (Finset.univ : Finset J)
  rw [← Finset.sum_product', ← Finset.sum_product']
  change |(∑ i ∈ S, (p i.1 * q i.2) * a i.1 i.2) -
    ∑ i ∈ S, (p i.1 * q i.2) * e i.1 i.2| ≤ _
  have hs : S = Finset.univ := by simp [S]
  rw [hs]
  refine abs_weighted_sum_le _ _ _ (fun i : I × J => h i.1 * k i.2) hC
    (fun i => he i.1 i.2) ?_
  rw [← hs]
  change (∑ i ∈ Finset.univ ×ˢ Finset.univ, |p i.1 * q i.2| * (h i.1 * k i.2)) ≤ _
  rw [Finset.sum_product' (f := fun i j => |p i * q j| * (h i * k j))]
  simp only [abs_mul]
  simp_rw [show ∀ i j, |p i| * |q j| * (h i * k j) =
    (|p i| * h i) * (|q j| * k j) by intros; ring]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul hp hq (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hk j)) hK

/-- Pulling a matrix product through a sum against a function of the two output labels. -/
theorem sum_pushWeight {X Y : Type*} [Fintype X] [Fintype Y]
    (L : ℕ) (hL : L ≠ 0) (P : Matrix X Y ℝ) (W : Matrix X X ℝ) (F : Y → Y → ℝ) :
    (∑ x, ∑ y, W x y * ∑ Y, ∑ Z, P x Y * P y Z * F Y Z) =
      (L : ℝ)^2 * ∑ Y, ∑ Z, pushWeight L P W Y Z * F Y Z := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have hp (U V : Y) :
      (L : ℝ)^2 * pushWeight L P W U V = ∑ x, ∑ y, P x U * W x y * P y V := by
    simp only [pushWeight, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hL', one_pow, one_mul]
    exact Finset.sum_comm
  simp only [Finset.mul_sum]
  simp_rw [← mul_assoc, hp, Finset.sum_mul]
  simp_rw [show ∀ x y U V, W x y * P x U * P y V * F U V =
    P x U * W x y * P y V * F U V by intros; ring]
  let f (x y : X) (U V : Y) := P x U * W x y * P y V * F U V
  change (∑ x, ∑ y, ∑ U, ∑ V, f x y U V) = ∑ U, ∑ V, ∑ x, ∑ y, f x y U V
  simp_rw [Finset.sum_comm (f := fun y U => ∑ V, f _ y U V)]
  rw [Finset.sum_comm (f := fun x U => ∑ y, ∑ V, f x y U V)]
  apply Finset.sum_congr rfl
  intro U _
  simp_rw [Finset.sum_comm (f := fun y V => f _ y U V)]
  exact Finset.sum_comm (f := fun x V => ∑ y, f x y U V)

/-- The column term of a symmetric pair sum can be collected with the row term. -/
theorem sum_symmetric_brackets {X : Type*} [Fintype X] (W : Matrix X X ℝ)
    (hw : W.transpose = W) (A : X → ℝ) :
    (∑ x, ∑ y, W x y * (A x + A y)) = 2 * ∑ x, rowMass W x * A x := by
  have hs (x y : X) : W y x = W x y := congrFun (congrFun hw x) y
  have h : (∑ x, ∑ y, W x y * A y) = ∑ x, rowMass W x * A x := by
    rw [Finset.sum_comm]
    simp_rw [hs, ← Finset.sum_mul, rowMass]
  simp only [mul_add, Finset.sum_add_distrib, h, ← Finset.sum_mul, rowMass, two_mul]

end SigmaModel.GradVelocityMassPair
