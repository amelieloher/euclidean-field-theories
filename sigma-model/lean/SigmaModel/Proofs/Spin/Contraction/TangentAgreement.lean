module

public import SigmaModel.Proofs.Spin.Contraction.AmbientOutput

/-!
# Agreement of tangent differentials

L3343 and L3422. The differential tested by the seminorm depends only
on the restriction of the smooth continuation to the spin product.
-/

public section

namespace SigmaModel.SpinContraction

open Bg Filter
open scoped Topology

private theorem tangent_normalized_curve {n : ℕ} (e : Sph n) (v : Amb n)
    (hv : inner ℝ (e : Amb n) v = 0) :
    HasDerivAt (fun t : ℝ => (normalizedSpin e ((e : Amb n) + t • v) : Amb n)) v 0 := by
  let q := fun t : ℝ => (e : Amb n) + t • v
  have hq : HasDerivAt q v 0 := by
    simpa [q] using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add (e : Amb n)
  have he : q 0 = (e : Amb n) := by simp [q]
  have hnorm : ‖q 0‖ = 1 := by simp [he]
  have hD : HasDerivAt (fun t => ‖q t‖) 0 0 := by
    have hs := hq.norm_sq
    rw [he, hv, mul_zero] at hs
    have H := hs.sqrt (by rw [hnorm]; norm_num)
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), zero_div, hnorm] using H
  have H := (hD.inv (by simp [hnorm])).smul hq
  change HasDerivAt (fun t => ‖q t‖⁻¹ • q t)
    (‖q 0‖⁻¹ • v + (-0 / ‖q 0‖ ^ 2) • q 0) 0 at H
  rw [hnorm] at H
  norm_num at H
  refine H.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ t : ℝ in 𝓝 0, q t ≠ 0 :=
    hq.continuousAt.eventually_ne (norm_ne_zero_iff.mp (by simp [hnorm]))
  filter_upwards [hne] with t ht
  exact normalizedSpin_coe e ht

/-- Two differentiable continuations equal on the sphere product have equal
differentials along every tangent spin direction. -/
theorem tangent_differential_agreement {X E : Type} [Fintype X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (q : Config X n)
    (v : X → Amb n) (hv : ∀ y, inner ℝ (q y : Amb n) (v y) = 0)
    (F G : (X → Amb n) → E)
    (hF : DifferentiableAt ℝ F (ambientConfig q)) (hG : DifferentiableAt ℝ G (ambientConfig q))
    (he : ∀ q : Config X n, F (ambientConfig q) = G (ambientConfig q)) :
    fderiv ℝ F (ambientConfig q) v = fderiv ℝ G (ambientConfig q) v := by
  let c (t : ℝ) : Config X n := fun y => normalizedSpin (q y) ((q y : Amb n) + t • v y)
  let a := fun t => ambientConfig (c t)
  have h₀ : a 0 = ambientConfig q := by
    funext y
    simp [a, c, ambientConfig]
  have hc : HasDerivAt a v 0 :=
    hasDerivAt_pi.mpr fun y => tangent_normalized_curve (q y) (v y) (hv y)
  have hF' := hF.hasFDerivAt
  have hG' := hG.hasFDerivAt
  rw [← h₀] at hF' hG'
  have hFd := hF'.comp_hasDerivAt 0 hc
  have hGd := hG'.comp_hasDerivAt 0 hc
  rw [h₀] at hFd hGd
  have heq : F ∘ a = G ∘ a := funext fun t => he (c t)
  rw [heq] at hFd
  exact hFd.unique hGd

end SigmaModel.SpinContraction
