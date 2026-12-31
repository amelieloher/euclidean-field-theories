module

public import Mathlib.Analysis.Calculus.MeanValue

/-! # The coupled segment estimate used at P2:L2670–2673. -/

public section

namespace SigmaModel.RegularWallFreeEnergy

open Finset

/-- Coordinate derivative bounds along a segment give a weighted coordinate estimate
for the difference of the endpoint values. -/
theorem norm_sub_le_weighted_segment {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → ℝ) → E} (hf : Differentiable ℝ f)
    (x y : ι → ℝ) (B : ι → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c,
      ‖fderiv ℝ f (AffineMap.lineMap x y t) (Pi.single c 1)‖ ≤ B c) :
    ‖f y - f x‖ ≤ ∑ c, B c * |y c - x c| := by
  let g : ℝ →ᵃ[ℝ] (ι → ℝ) := AffineMap.lineMap x y
  have hseg t : HasDerivAt (f ∘ g) (fderiv ℝ f (g t) (y-x)) t :=
    (hf (g t)).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hsum : y-x = ∑ c, ((y-x) c) • Pi.single c (1 : ℝ) := by
    funext c
    simp [Pi.single_apply, smul_eq_mul]
  have hderiv t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖fderiv ℝ f (g t) (y-x)‖ ≤ ∑ c, B c * |y c-x c| := by
    conv_lhs => rw [hsum, map_sum]
    refine (norm_sum_le ..).trans ?_
    apply sum_le_sum
    intro c _
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB t ht c) (abs_nonneg _)
  simpa [g, Function.comp_def] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hseg t).hasDerivWithinAt) (fun t ht => hderiv t (Set.Ico_subset_Icc_self ht))

end SigmaModel.RegularWallFreeEnergy
