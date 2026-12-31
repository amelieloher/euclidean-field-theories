module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Squared-chord Taylor estimate, P2:L3982–3990
A global first-order Taylor estimate in normed spaces.
-/

public section

namespace SigmaModel.Sampling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform derivative bounds imply a cubic error for the squared chord. -/
theorem squared_chord_error {q : E → F} (hq : ContDiff ℝ 2 q) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ x, ‖fderiv ℝ q x‖ ≤ A)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 q x‖ ≤ B) (x y : E) :
    ‖q y - q x‖ ≤ A * ‖y - x‖ ∧
      |‖q y - q x‖ ^ 2 - ‖fderiv ℝ q x (y - x)‖ ^ 2| ≤
        2 * A * B * ‖y - x‖ ^ 3 := by
  have hd := hq.differentiable (by norm_num)
  have hdd := (hq.fderiv_right (by norm_num : (1 : WithTop ENat) + 1 ≤ 2)).differentiable
    (by norm_num)
  have hder (z : E) : ‖fderiv ℝ (fderiv ℝ q) z‖ ≤ B := by
    have h := h₂ z
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
    exact h
  have hLip (z : E) : ‖fderiv ℝ q z - fderiv ℝ q x‖ ≤ B * ‖z - x‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hdd w) (fun w _ => hder w) (Set.mem_univ x) (Set.mem_univ z)
  have hch : ‖q y - q x‖ ≤ A * ‖y - x‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd w) (fun w _ => h₁ w) (Set.mem_univ x) (Set.mem_univ y)
  let S := Metric.closedBall x ‖y - x‖
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S, dist_eq_norm]
  let g : E → F := fun z => q z - fderiv ℝ q x z
  have hg (z : E) : HasFDerivAt g (fderiv ℝ q z - fderiv ℝ q x) z :=
    (hd z).hasFDerivAt.sub (fderiv ℝ q x).hasFDerivAt
  have hr := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hg z).differentiableAt)
    (C := B * ‖y - x‖) (fun z hz => by
      rw [(hg z).fderiv]
      exact (hLip z).trans (mul_le_mul_of_nonneg_left
        (by simpa [S, dist_eq_norm] using hz) hB)) hx hy
  have herr : ‖q y - q x - fderiv ℝ q x (y - x)‖ ≤ B * ‖y - x‖ ^ 2 := by
    convert hr using 1
    · congr 1
      simp only [g, map_sub]
      abel
    · ring
  have hlin : ‖fderiv ℝ q x (y - x)‖ ≤ A * ‖y - x‖ :=
    ((fderiv ℝ q x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₁ x) (norm_nonneg _))
  refine ⟨hch, ?_⟩
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ (2 * (A * ‖y - x‖)) * (B * ‖y - x‖ ^ 2) := by
      apply mul_le_mul
      · linarith
      · exact (abs_norm_sub_norm_le _ _).trans herr
      · positivity
      · positivity
    _ = _ := by ring

end SigmaModel.Sampling
