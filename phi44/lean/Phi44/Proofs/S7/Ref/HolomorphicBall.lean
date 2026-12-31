module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform perturbation estimate on complex balls

The estimate passes from uniform boundedness on a fixed neighborhood
to nonvanishing on a smaller neighborhood in paper lines 665–669. Cauchy's estimate applies along complex lines.
-/

open Filter Metric

namespace Phi44.Proofs

private theorem holomorphicLine_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {x v : E} {ρ B : ℝ} (hρ : 0 < ρ) (hv : v ≠ 0) (hV : ‖v‖ ≤ ρ / 2)
    (hF : DifferentiableOn ℂ F (closedBall x ρ))
    (hB : ∀ w ∈ closedBall x ρ, ‖F w‖ ≤ B)
    {t : ℂ} (ht : t ∈ closedBall 0 1) :
    ‖deriv (fun u : ℂ => F (x + u • v)) t‖ ≤ B / (ρ / (2 * ‖v‖)) := by
  let R := ρ / (2 * ‖v‖)
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hR : 0 < R := by dsimp only [R]; positivity
  have ht' : ‖t‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using ht
  have hMap : Set.MapsTo (fun u : ℂ => x + u • v) (closedBall t R) (closedBall x ρ) := by
    intro u hu
    have hu' : ‖u - t‖ ≤ R := mem_closedBall_iff_norm.mp hu
    have htu : ‖u‖ ≤ R + 1 := (norm_le_norm_sub_add u t).trans (add_le_add hu' ht')
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
    have hRV : (R + 1) * ‖v‖ = ρ / 2 + ‖v‖ := by dsimp only [R]; field_simp [hp.ne']
    exact (mul_le_mul_of_nonneg_right htu hp.le).trans (by rw [hRV]; linarith)
  have hD : DifferentiableOn ℂ (fun u : ℂ => F (x + u • v)) (closedBall t R) :=
    hF.comp (by fun_prop) hMap
  have hDC : DiffContOnCl ℂ (fun u : ℂ => F (x + u • v)) (ball t R) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball t hR.ne']
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hDC
    (fun u hu => hB _ (hMap (sphere_subset_closedBall hu)))

/-- A holomorphic function bounded on a complex ball changes by at most
a constant times displacement on the ball of half the radius. -/
public theorem ref_holomorphicBall_change_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → ℂ) {x z : E} {ρ B : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (closedBall x ρ)) (hB : ∀ w ∈ closedBall x ρ, ‖F w‖ ≤ B)
    (hz : z ∈ closedBall x (ρ / 2)) :
    ‖F z - F x‖ ≤ (2 * B / ρ) * ‖z - x‖ := by
  by_cases hzx : z = x
  · simp [hzx]
  let v := z - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hzx
  have hV : ‖v‖ ≤ ρ / 2 := mem_closedBall_iff_norm.mp hz
  let G := fun u : ℂ => F (x + u • v)
  have hD (t : ℂ) (ht : t ∈ closedBall 0 1) : DifferentiableAt ℂ G t := by
    have hMap : x + t • v ∈ ball x ρ := by
      have ht' : ‖t‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using ht
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
      exact ((mul_le_of_le_one_left (norm_nonneg v) ht').trans hV).trans_lt (half_lt_self hρ)
    have hDF := hF.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hMap) ball_subset_closedBall)
    exact hDF.comp t (by fun_prop)
  have h1 : (1 : ℂ) ∈ closedBall 0 1 := by simp
  have h0 : (0 : ℂ) ∈ closedBall 0 1 := by simp
  have hconv : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  have he := hconv.norm_image_sub_le_of_norm_deriv_le hD
    (fun t ht => holomorphicLine_cauchy hρ hv hV hF hB ht) h0 h1
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hf : B / (ρ / (2 * ‖v‖)) = (2 * B / ρ) * ‖v‖ := by
    field_simp [hρ.ne', hvp.ne']
  have hvx : x + v = z := by dsimp [v]; abel
  simpa only [G, zero_smul, one_smul, add_zero, hvx, sub_zero, norm_one, mul_one, hf] using he

end Phi44.Proofs
