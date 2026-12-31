module

public import SigmaModel.Defs.JoinCont.Path
public import SigmaModel.Proofs.Geom.Sampling.TaylorEstimate
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth chord estimates for DelSmoothIncrement
P2:L4482–4488 and P2:L4507. A common first-derivative modulus controls the
linearized squared chords and the continuum energy density.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Set

/-- Taylor comparison on a segment using only a bound for the derivative oscillation. -/
theorem squared_chord_of_derivative_oscillation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s) {q : E → F} {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hq : ∀ z ∈ s, DifferentiableAt ℝ q z) {B ω : ℝ}
    (hB : ∀ z ∈ s, ‖fderiv ℝ q z‖ ≤ B)
    (hω : ∀ z ∈ s, ‖fderiv ℝ q z - fderiv ℝ q x‖ ≤ ω) :
    ‖q y - q x‖ ≤ B * ‖y - x‖ ∧
      |‖q y - q x‖ ^ 2 - ‖fderiv ℝ q x (y - x)‖ ^ 2| ≤
        2 * B * ω * ‖y - x‖ ^ 2 := by
  have hch := hs.norm_image_sub_le_of_norm_fderiv_le hq hB hx hy
  let g : E → F := fun z => q z - fderiv ℝ q x z
  have hg (z : E) (hz : z ∈ s) : HasFDerivAt g (fderiv ℝ q z - fderiv ℝ q x) z :=
    (hq z hz).hasFDerivAt.sub (fderiv ℝ q x).hasFDerivAt
  have hr := hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hg z hz).differentiableAt)
    (fun z hz => by rw [(hg z hz).fderiv]; exact hω z hz) hx hy
  have herr : ‖q y - q x - fderiv ℝ q x (y - x)‖ ≤ ω * ‖y - x‖ := by
    convert hr using 1
    congr 1
    simp only [g, map_sub]
    abel
  have hlin : ‖fderiv ℝ q x (y - x)‖ ≤ B * ‖y - x‖ :=
    ((fderiv ℝ q x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))
  refine ⟨hch, ?_⟩
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ (2 * (B * ‖y - x‖)) * (ω * ‖y - x‖) := by
      apply mul_le_mul
      · linarith
      · exact (abs_norm_sub_norm_le _ _).trans herr
      · positivity
      · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
        positivity
    _ = _ := by ring

theorem fderiv_eq_of_agreesOutsideDisk {v w : JoinContField} {r : ℝ}
    (he : Set.EqOn v w (joinContDisk r)ᶜ) {x : E2} (hx : r < ‖x‖) :
    fderiv ℝ v x = fderiv ℝ w x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact he (by simpa [joinContDisk, Metric.mem_closedBall, dist_zero_right] using hy)

theorem density_oscillation {v : JoinContField} {B ω : ℝ} {x y : E2}
    (hx : ‖fderiv ℝ v x‖ ≤ B) (hy : ‖fderiv ℝ v y‖ ≤ B)
    (hω : ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ ω) :
    |insertionEnergyDensity v x - insertionEnergyDensity v y| ≤ 2 * B * ω := by
  have hterm (i : Fin 2) :
      |‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2 -
        ‖fderiv ℝ v y (EuclideanSpace.single i 1)‖ ^ 2| ≤ 2 * B * ω := by
    let e : E2 := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e]
    have hx' : ‖fderiv ℝ v x e‖ ≤ B := by
      simpa [he] using
        ((fderiv ℝ v x).le_opNorm e).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hy' : ‖fderiv ℝ v y e‖ ≤ B := by
      simpa [he] using
        ((fderiv ℝ v y).le_opNorm e).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    have hd : |‖fderiv ℝ v x e‖ - ‖fderiv ℝ v y e‖| ≤ ω := by
      apply (abs_norm_sub_norm_le _ _).trans
      have h := (fderiv ℝ v x - fderiv ℝ v y).le_opNorm e
      rw [he, mul_one, sub_apply] at h
      exact h.trans hω
    change |‖fderiv ℝ v x e‖ ^ 2 - ‖fderiv ℝ v y e‖ ^ 2| ≤ _
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) hd (abs_nonneg _) (by linarith [norm_nonneg (fderiv ℝ v x e)])
  unfold insertionEnergyDensity
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ← sub_div, abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
  have h := abs_add_le
    (‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ ^ 2 -
      ‖fderiv ℝ v y (EuclideanSpace.single 0 1)‖ ^ 2)
    (‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖ ^ 2 -
      ‖fderiv ℝ v y (EuclideanSpace.single 1 1)‖ ^ 2)
  rw [← add_sub_add_comm] at h
  linarith [hterm 0, hterm 1]

end SigmaModel.DelSmoothIncrement
