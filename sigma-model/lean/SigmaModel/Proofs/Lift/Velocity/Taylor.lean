module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Lift.FlatKinetic.Jets

/-!
First-order Taylor estimates with pointwise two-jets, used for the chart
differential in LiftVelocityExpansion, L4040.
-/

public section

namespace SigmaModel.LiftVelocity

open LiftFlatScore ContinuousLinearMap Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine Taylor remainder has a two-jet bounded by a second derivative
bound on a convex ball times the square of its radius. -/
theorem affine_remainder_jet {f : E → ℝ} {R A : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A)
    (h : ∀ x ∈ Metric.closedBall (0 : E) R, ContDiffAt ℝ 2 f x ∧
      ‖iteratedFDeriv ℝ 2 f x‖ ≤ A) {x : E} (hx : ‖x‖ ≤ R) :
    JetAt 2 (fun y => f y - f 0 - fderiv ℝ f 0 y) x (A * R ^ 2) := by
  let S := Metric.closedBall (0 : E) R
  have hz : (0 : E) ∈ S := by simp [S, Metric.mem_closedBall, dist_self]; linarith
  have hxs : x ∈ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
  have hs : Convex ℝ S := convex_closedBall _ _
  have hf (y : E) (hy : y ∈ S) : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((h y hy).1.fderiv_right (by norm_num : (1 : WithTop ENat) + 1 ≤ 2)).differentiableAt
      (by norm_num)
  have hdf (y : E) (hy : y ∈ S) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ A := by
    have hh := (h y hy).2
    rw [← norm_iteratedFDeriv_fderiv] at hh
    simpa [norm_iteratedFDeriv_one] using hh
  have hd (y : E) (hy : y ∈ S) :
      ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ A * R := by
    have he := hs.norm_image_sub_le_of_norm_fderiv_le hf hdf hz hy
    rw [sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hy) hA)
  let F := fun y => f y - f 0 - fderiv ℝ f 0 y
  have hFcd (y : E) (hy : y ∈ S) : ContDiffAt ℝ 2 F y :=
    ((h y hy).1.sub contDiffAt_const).sub (fderiv ℝ f 0).contDiff.contDiffAt
  have hFd (y : E) (hy : y ∈ S) : fderiv ℝ F y = fderiv ℝ f y - fderiv ℝ f 0 := by
    have hdy := (h y hy).1.differentiableAt (by norm_num)
    exact ((hdy.hasFDerivAt.sub_const (f 0)).sub
      (fderiv ℝ f 0).hasFDerivAt).fderiv
  have hval : ‖F x‖ ≤ A * R ^ 2 := by
    have hh := hs.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hFcd y hy).differentiableAt (by norm_num))
      (C := A * R) (fun y hy => by rw [hFd y hy]; exact hd y hy) hz hxs
    have hzero : F 0 = 0 := by simp [F]
    rw [hzero, sub_zero, sub_zero] at hh
    calc
      _ ≤ A * R * R := hh.trans (mul_le_mul_of_nonneg_left hx (by positivity))
      _ = _ := by ring
  refine ⟨hFcd x hxs, fun j hj => ?_⟩
  interval_cases j
  · simpa only [norm_iteratedFDeriv_zero] using hval
  · rw [norm_iteratedFDeriv_one, hFd x hxs]
    exact (hd x hxs).trans (mul_le_mul_of_nonneg_left (by nlinarith) hA)
  · have hfc := (h x hxs).1
    change ‖iteratedFDeriv ℝ 2 F x‖ ≤ _
    have he : iteratedFDeriv ℝ 2 F x = iteratedFDeriv ℝ 2 f x := by
      unfold F
      rw [show (fun y => f y - f 0 - (fderiv ℝ f 0) y) =
        (fun y => f y - f 0) - (⇑(fderiv ℝ f 0)) from rfl,
        iteratedFDeriv_sub_apply (hfc.sub contDiffAt_const)
          (fderiv ℝ f 0).contDiff.contDiffAt,
        show (fun y => f y - f 0) = f - (fun _ => f 0) from rfl,
        iteratedFDeriv_sub_apply hfc contDiffAt_const]
      have hzero : iteratedFDeriv ℝ 2 (⇑(fderiv ℝ f 0)) x = 0 := by
        apply norm_eq_zero.mp
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (⇑(fderiv ℝ f 0)) =
          fun _ => fderiv ℝ f 0 from funext fun _ => ContinuousLinearMap.fderiv _]
        simp [iteratedFDeriv_succ_const]
      rw [hzero, iteratedFDeriv_succ_const (n := 1), Pi.zero_apply, sub_zero, sub_zero]
    rw [he]
    exact ((h x hxs).2).trans (le_mul_of_one_le_right hA (one_le_pow₀ hR))

end SigmaModel.LiftVelocity
