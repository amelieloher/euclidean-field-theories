module

public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Proofs.Euclid.Pair.ResponseMoment
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# ConditionalInverse: comparison along the coupled coordinate segment
P2:L2574–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open MeasureTheory Finset
open scoped ENNReal NNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bound on every coordinate derivative gives a weighted difference bound along a segment. -/
theorem norm_sub_le_weighted_coordinates {f : (ι → ℝ) → F} (hf : Differentiable ℝ f)
    (B : ι → ℝ) (hB : ∀ z c, ‖fderiv ℝ f z (Pi.single c 1)‖ ≤ B c)
    (x y : ι → ℝ) :
    ‖f y-f x‖ ≤ ∑ c, B c * |y c - x c| := by
  let g : ℝ →ᵃ[ℝ] (ι → ℝ) := AffineMap.lineMap x y
  have hseg t : HasDerivAt (f ∘ g) (fderiv ℝ f (g t) (y-x)) t :=
    (hf (g t)).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hsum : y-x = ∑ c, ((y-x) c) • Pi.single c (1 : ℝ) := by
    funext c
    simp [Pi.single_apply, smul_eq_mul]
  have hderiv t : ‖fderiv ℝ f (g t) (y-x)‖ ≤ ∑ c, B c * |y c-x c| := by
    conv_lhs => rw [hsum, map_sum]
    refine (norm_sum_le ..).trans ?_
    apply sum_le_sum
    intro c _
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ _) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hseg t).hasDerivWithinAt) (fun t _ => hderiv t)
  simpa [g, Function.comp_def] using h

/-- Weighted differences transfer to coupled scalar-coordinate moments. -/
theorem coordinate_difference_lp {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : (ι → ℝ) → F} (hf : Differentiable ℝ f)
    (B : ι → ℝ) (hB : ∀ z c, ‖fderiv ℝ f z (Pi.single c 1)‖ ≤ B c)
    (x y : X → ι → ℝ) (hx : Measurable x) (hy : Measurable y)
    {p : ℝ≥0} (hp : 1 ≤ p) (A : ι → ℝ)
    (hm : ∀ c, MemLp (fun ω => y ω c - x ω c) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun ω => y ω c - x ω c) ≤ A c) :
    MemLp (fun ω => f (y ω) - f (x ω)) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun ω => f (y ω) - f (x ω)) ≤ ∑ c, B c * A c := by
  classical
  have hsm : AEStronglyMeasurable (fun ω => f (y ω) - f (x ω)) μ :=
    (hf.continuous.comp_aestronglyMeasurable hy.aestronglyMeasurable).sub
      (hf.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
  exact EuclidPair.sum_majorant_lp hp hsm (fun c ω => B c * |y ω c - x ω c|)
    (fun c => B c * A c) (fun c => by
      have hc := (hm c).1
      have h₀ : 0 ≤ B c := (norm_nonneg _).trans (hB 0 c)
      have he : (fun ω => B c * |y ω c - x ω c|) = B c • (fun ω => ‖y ω c - x ω c‖) := by
        rfl
      rw [he, lpNorm_const_smul, lpNorm_norm hc.aestronglyMeasurable, Real.nnnorm_of_nonneg h₀]
      exact ⟨hc.norm.const_smul _, mul_le_mul_of_nonneg_left (hm c).2 h₀⟩)
    (fun ω => norm_sub_le_weighted_coordinates hf B hB (x ω) (y ω))

end

end SigmaModel.ConditionalInverse
