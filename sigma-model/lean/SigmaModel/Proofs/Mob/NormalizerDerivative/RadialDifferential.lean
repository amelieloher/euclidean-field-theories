module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Radial differential in a real inner product space

The derivative formula and an annular Lipschitz bound used at L5308–L5311.
-/

public section

namespace SigmaModel

namespace MobNormalizerDerivative

open ContinuousLinearMap InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_hasFDerivAt {z : E} (hz : ‖z‖ ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hz)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext w
  simp [two_smul]
  field_simp
  ring

/-- Differentiating radial normalization at a point where the denominator has
the value and derivative of the radius. -/
theorem hasFDerivAt_radial_of {f : ℝ → ℝ} {z : E} (hz : ‖z‖ ≠ 0)
    (hv : f ‖z‖ = ‖z‖) (hd : HasDerivAt f 1 ‖z‖) :
    HasFDerivAt (fun x : E => (f ‖x‖)⁻¹ • x)
      (‖z‖⁻¹ • (ContinuousLinearMap.id ℝ E -
        rankOne ℝ (‖z‖⁻¹ • z) (‖z‖⁻¹ • z))) z := by
  have h := (hasDerivAt_inv (show f ‖z‖ ≠ 0 by rwa [hv])).comp_hasFDerivAt z
    (hd.comp_hasFDerivAt z (norm_hasFDerivAt hz))
  have hd' := h.smul (hasFDerivAt_id (𝕜 := ℝ) z)
  refine hd'.congr_fderiv ?_
  ext w
  simp only [Function.comp_apply, hv, add_apply, smul_apply, id_apply, smulRight_apply,
    one_mul, smul_eq_mul, sub_apply, rankOne_apply, real_inner_smul_left,
    innerSL_apply_apply, smul_sub, smul_smul, id]
  have he : -(‖z‖ ^ 2)⁻¹ * ‖z‖⁻¹ * inner ℝ z w =
      -(‖z‖⁻¹ * (‖z‖⁻¹ * inner ℝ z w * ‖z‖⁻¹)) := by
    field_simp
  rw [he, neg_smul, sub_eq_add_neg]

private theorem norm_unit_rankOne_sub_le {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖rankOne ℝ u u - rankOne ℝ v v‖ ≤ 2 * ‖u - v‖ := by
  have he : rankOne ℝ u u - rankOne ℝ v v =
      rankOne ℝ (u - v) u + rankOne ℝ v (u - v) := by
    ext w
    simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖rankOne ℝ (u - v) u‖ + ‖rankOne ℝ v (u - v)‖ := norm_add_le _ _
    _ = _ := by rw [norm_rankOne, norm_rankOne, hu, hv]; ring

/-- Uniform Lipschitz estimate for radial differentials at radii bounded below by `a`. -/
theorem norm_radialDifferential_sub_le {z w : E} {a : ℝ} (ha : 0 < a)
    (hz : a ≤ ‖z‖) (hw : a ≤ ‖w‖) :
    ‖‖z‖⁻¹ • (ContinuousLinearMap.id ℝ E - rankOne ℝ (‖z‖⁻¹ • z) (‖z‖⁻¹ • z)) -
      ‖w‖⁻¹ • (ContinuousLinearMap.id ℝ E - rankOne ℝ (‖w‖⁻¹ • w) (‖w‖⁻¹ • w))‖ ≤
      6 * a⁻¹ ^ 2 * ‖z - w‖ := by
  let r := ‖z‖
  let s := ‖w‖
  let u := r⁻¹ • z
  let v := s⁻¹ • w
  let P (e : E) := ContinuousLinearMap.id ℝ E - rankOne ℝ e e
  have hr : 0 < r := ha.trans_le hz
  have hs : 0 < s := ha.trans_le hw
  have hri : r⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hr ha).2 hz
  have hsi : s⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hs ha).2 hw
  have hu : ‖u‖ = 1 := by
    rw [show u = r⁻¹ • z from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    change r⁻¹ * r = 1
    exact inv_mul_cancel₀ hr.ne'
  have hv : ‖v‖ = 1 := by
    rw [show v = s⁻¹ • w from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    change s⁻¹ * s = 1
    exact inv_mul_cancel₀ hs.ne'
  have hrs : |s - r| ≤ ‖z - w‖ := by
    simpa only [r, s, norm_sub_rev w z] using abs_norm_sub_norm_le w z
  have hinv : |r⁻¹ - s⁻¹| * s = |s - r| * r⁻¹ := calc
    _ = |(r⁻¹ - s⁻¹) * s| := by rw [abs_mul, abs_of_pos hs]
    _ = |(s - r) * r⁻¹| := by congr 1; field_simp
    _ = _ := by rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
  have hinv' : |r⁻¹ - s⁻¹| ≤ a⁻¹ ^ 2 * ‖z - w‖ := calc
    _ = (|s - r| * r⁻¹) * s⁻¹ := by
      rw [← hinv, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    _ ≤ (‖z - w‖ * a⁻¹) * a⁻¹ := by gcongr
    _ = _ := by ring
  have huv : ‖u - v‖ ≤ 2 * a⁻¹ * ‖z - w‖ := by
    have he : u - v = r⁻¹ • (z - w) + (r⁻¹ - s⁻¹) • w := by
      dsimp [u, v]
      rw [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖r⁻¹ • (z - w)‖ + ‖(r⁻¹ - s⁻¹) • w‖ := norm_add_le _ _
      _ = r⁻¹ * ‖z - w‖ + |s - r| * r⁻¹ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        exact congrArg (fun x => r⁻¹ * ‖z - w‖ + x) hinv
      _ ≤ a⁻¹ * ‖z - w‖ + ‖z - w‖ * a⁻¹ := by gcongr
      _ = _ := by ring
  have hp : ‖P v‖ ≤ 2 := calc
    _ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖rankOne ℝ v v‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_rankOne, hv]; linarith [norm_id_le (𝕜 := ℝ) (E := E)]
  have hp' : ‖P u - P v‖ ≤ 2 * ‖u - v‖ := by
    have he : P u - P v = -(rankOne ℝ u u - rankOne ℝ v v) := by
      dsimp [P]
      abel
    rw [he, norm_neg]
    exact norm_unit_rankOne_sub_le hu hv
  change ‖r⁻¹ • P u - s⁻¹ • P v‖ ≤ _
  have he : r⁻¹ • P u - s⁻¹ • P v =
      r⁻¹ • (P u - P v) + (r⁻¹ - s⁻¹) • P v := by
    rw [smul_sub r⁻¹ (P u) (P v), sub_smul r⁻¹ s⁻¹ (P v)]
    abel
  rw [he]
  calc
    _ ≤ ‖r⁻¹ • (P u - P v)‖ + ‖(r⁻¹ - s⁻¹) • P v‖ := norm_add_le _ _
    _ = r⁻¹ * ‖P u - P v‖ + |r⁻¹ - s⁻¹| * ‖P v‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    _ ≤ a⁻¹ * (2 * (2 * a⁻¹ * ‖z - w‖)) + (a⁻¹ ^ 2 * ‖z - w‖) * 2 := by
      gcongr
      exact hp'.trans (mul_le_mul_of_nonneg_left huv (by norm_num))
    _ = _ := by ring

end MobNormalizerDerivative

end SigmaModel
