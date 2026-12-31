module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kinetic cancellation in the flat score

For `LiftFlatScore` (L3883–L3890 and L3896–L3898), subtract the frozen action,
linear term and quadratic term in the parent coordinates.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem kinetic_pair (t d f : ℝ) (v w x y r : E)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hr : v - w = t • r)
    (hx : inner ℝ v x = 0) (hy : inner ℝ w y = 0) :
    inner ℝ (v + t • x + (t ^ 2 * d) • v) (w + t • y + (t ^ 2 * f) • w) =
      inner ℝ v w + t * (inner ℝ v y + inner ℝ x w) + t ^ 2 * inner ℝ x y +
        t ^ 2 * (d + f) + t ^ 4 *
          (-(d + f) * ‖r‖ ^ 2 / 2 + d * inner ℝ r y - f * inner ℝ x r +
            d * f * inner ℝ v w) := by
  have hnorm := congrArg (fun a : E => ‖a‖ ^ 2) hr
  simp only [norm_sub_sq_real, hv, hw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hnorm
  have hvw : inner ℝ v w = 1 - t ^ 2 * ‖r‖ ^ 2 / 2 := by linarith
  have hvy : inner ℝ v y = t * inner ℝ r y := by
    have h := congrArg (fun a : E => inner ℝ a y) hr
    simpa [inner_sub_left, hy, real_inner_smul_left] using h
  have hxw : inner ℝ x w = -(t * inner ℝ x r) := by
    have h := congrArg (fun a : E => inner ℝ x a) hr
    simp only [inner_sub_right, real_inner_smul_right] at h
    have hx' : inner ℝ x v = 0 := by rw [real_inner_comm]; exact hx
    rw [hx'] at h
    linarith only [h]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  generalize inner ℝ v w = a at *
  rw [hvy, hxw]
  linear_combination (t ^ 2 * (d + f)) * hvw

/-- The kinetic comparison is exactly fourth order in the common small chart scale.
Each summand uses only its two sites. -/
theorem kinetic_defect {X : Type*} [Fintype X]
    (K : X → X → ℝ) (t : ℝ) (v y q : X → E) (d : X → ℝ) (r : X → X → E)
    (hrows : ∀ i, ∑ j, K i j = 0) (hsymm : ∀ i j, K i j = K j i)
    (hv : ∀ i, ‖v i‖ = 1) (hy : ∀ i, inner ℝ (v i) (y i) = 0)
    (hq : ∀ i, q i = v i + t • y i + (t ^ 2 * d i) • v i)
    (hr : ∀ i j, v i - v j = t • r i j) :
    (∑ i, ∑ j, K i j * (inner ℝ (q i) (q j) - inner ℝ (v i) (v j))) -
      2 * t * (∑ i, ∑ j, K i j * inner ℝ (y i) (v j)) -
      t ^ 2 * (∑ i, ∑ j, K i j * inner ℝ (y i) (y j)) =
    t ^ 4 * ∑ i, ∑ j, K i j *
      (-(d i + d j) * ‖r i j‖ ^ 2 / 2 + d i * inner ℝ (r i j) (y j) -
        d j * inner ℝ (y i) (r i j) + d i * d j * inner ℝ (v i) (v j)) := by
  classical
  have hcols (j) : ∑ i, K i j = 0 := by
    simpa only [fun i => hsymm i j] using hrows j
  have hlin : (∑ i, ∑ j, K i j * inner ℝ (v i) (y j)) =
      ∑ i, ∑ j, K i j * inner ℝ (y i) (v j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm (v j), hsymm j i]
  have hd₁ : (∑ i, ∑ j, K i j * d i) = 0 := by
    simp only [← Finset.sum_mul, hrows, zero_mul, Finset.sum_const_zero]
  have hd₂ : (∑ i, ∑ j, K i j * d j) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcols, zero_mul, Finset.sum_const_zero]
  let err i j := -(d i + d j) * ‖r i j‖ ^ 2 / 2 + d i * inner ℝ (r i j) (y j) -
    d j * inner ℝ (y i) (r i j) + d i * d j * inner ℝ (v i) (v j)
  have hid (i j) :
      K i j * (inner ℝ (q i) (q j) - inner ℝ (v i) (v j)) =
        t * (K i j * inner ℝ (v i) (y j)) + t * (K i j * inner ℝ (y i) (v j)) +
          t ^ 2 * (K i j * inner ℝ (y i) (y j)) + t ^ 2 * (K i j * d i) +
          t ^ 2 * (K i j * d j) + t ^ 4 * (K i j * err i j) := by
    rw [hq i, hq j, kinetic_pair t _ _ _ _ _ _ _ (hv i) (hv j) (hr i j) (hy i) (hy j)]
    dsimp [err]
    ring
  change _ = t ^ 4 * ∑ i, ∑ j, K i j * err i j
  simp only [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hlin, hd₁, hd₂, mul_zero,
    add_zero]
  ring

end SigmaModel.LiftFlatScore
