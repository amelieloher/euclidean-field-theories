module

public import SigmaModel.Statements.Bg.Sphere.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# TangentDerivativeCongr

L213–L215 defines the spherical gradient using any smooth extension.
A normalized affine curve realizes each tangent velocity.
-/

public section

namespace SigmaModel.Bg

private noncomputable def tangentCurve {n : ℕ} (q : Sph n) (v : Amb n) (t : ℝ) : Amb n :=
  ‖(q : Amb n) + t • v‖⁻¹ • ((q : Amb n) + t • v)

private theorem tangentCurve_mem {n : ℕ} (q : Sph n) (v : Amb n)
    (hv : inner ℝ (q : Amb n) v = 0) (t : ℝ) :
    tangentCurve q v t ∈ Metric.sphere (0 : Amb n) 1 := by
  have hinner : inner ℝ (q : Amb n) ((q : Amb n) + t • v) = 1 := by
    simp [inner_add_right, inner_smul_right, hv]
  have hn : ‖(q : Amb n) + t • v‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero.mp h, inner_zero_right] at hinner
    exact zero_ne_one hinner
  rw [Metric.mem_sphere, dist_zero_right, tangentCurve, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ hn

private theorem tangentCurve_hasDerivAt {n : ℕ} (q : Sph n) (v : Amb n)
    (hv : inner ℝ (q : Amb n) v = 0) :
    HasDerivAt (tangentCurve q v) v 0 := by
  let w : ℝ → Amb n := fun t => (q : Amb n) + t • v
  have hw0 : w 0 = (q : Amb n) := by simp [w]
  have hw : HasDerivAt w v 0 := by
    have h := (hasDerivAt_const 0 (q : Amb n)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const v)
    change HasDerivAt w (0 + 1 • v) 0 at h
    simpa only [zero_add, one_smul] using h
  have hn : HasDerivAt (fun t => ‖w t‖) 0 0 := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), hw0, hv] using
      hw.norm_sq.sqrt (by simp [hw0])
  have hi : HasDerivAt (fun t => ‖w t‖⁻¹) 0 0 := by
    have h := hn.inv (by simp [hw0])
    change HasDerivAt (fun t => ‖w t‖⁻¹) (-0 / ‖w 0‖ ^ 2) 0 at h
    simpa only [neg_zero, zero_div] using h
  have h := hi.smul hw
  change HasDerivAt (tangentCurve q v) (‖w 0‖⁻¹ • v + (0 : ℝ) • w 0) 0 at h
  simpa only [hw0, norm_eq_of_mem_sphere, inv_one, one_smul, zero_smul, add_zero] using h

theorem TangentDerivativeCongr.proof : TangentDerivativeCongr.Stmt := by
  intro ι E _ _ _ n F G hF hG hFG q v hv
  let c : ℝ → ι → Amb n := fun t x => tangentCurve (q x) (v x) t
  have hc0 : c 0 = ambientConfig q := by
    funext x
    simp [c, tangentCurve, ambientConfig]
  have hc : HasDerivAt c v 0 := hasDerivAt_pi.mpr fun x =>
    tangentCurve_hasDerivAt (q x) (v x) (hv x)
  have hFc := ((hF.differentiable (by simp)).differentiableAt (x := c 0)).hasFDerivAt
    |>.comp_hasDerivAt 0 hc
  have hGc := ((hG.differentiable (by simp)).differentiableAt (x := c 0)).hasFDerivAt
    |>.comp_hasDerivAt 0 hc
  have heq : F ∘ c = G ∘ c := by
    funext t
    exact hFG (fun x => ⟨c t x, tangentCurve_mem (q x) (v x) (hv x) t⟩)
  rw [← heq] at hGc
  simpa only [hc0] using hFc.unique hGc

end SigmaModel.Bg
