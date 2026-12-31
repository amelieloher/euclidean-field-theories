module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiating along a moving spatial point

The spatial derivative bounds in the Feynman–Kac regularity statement are uniform in time.
A uniform Taylor estimate therefore suffices for the chain rule in
Step 1 of the proof of Proposition 5.6.
-/

open Filter Metric Set
open scoped ContDiff Topology

namespace KPZ.Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem uniform_taylor {f : E → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) (x y : E) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ B * ‖y - x‖ ^ 2 := by
  let D := fderiv ℝ f
  have hd : Differentiable ℝ D :=
    ((contDiff_succ_iff_fderiv (n := 1)).1 hf).2.2.differentiable one_ne_zero
  have hLip (z : E) : ‖D z - D x‖ ≤ B * ‖z - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hd w) (fun w _ => hb w)
      (mem_univ _) (mem_univ _)
  let g (z : E) := f z - D x z
  have hg (z : E) : HasFDerivAt g (D z - D x) z :=
    ((hf.differentiable (by norm_num) z).hasFDerivAt).sub (D x).hasFDerivAt
  have hs := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hg z).differentiableAt)
    (fun z hz => by
      rw [(hg z).fderiv]
      exact (hLip z).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hB))
    (show x ∈ closedBall x ‖y - x‖ by simp)
    (show y ∈ closedBall x ‖y - x‖ by simp [mem_closedBall, dist_eq_norm])
  simpa only [g, map_sub, sub_sub_sub_comm, pow_two, mul_assoc] using hs

private theorem tendsto_spatial_direction {f : ℝ → E → ℝ} {t : ℝ} {I : Set ℝ}
    (hI : I ∈ 𝓝 t) (ht : t ∈ I) (hc : ∀ y, ContinuousAt (fun s => f s y) t)
    (hf : ∀ s ∈ I, ContDiff ℝ 2 (f s)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s ∈ I, ∀ x, ‖fderiv ℝ (fderiv ℝ (f s)) x‖ ≤ B) (x v : E) :
    Tendsto (fun s => fderiv ℝ (f s) x v) (𝓝 t) (𝓝 (fderiv ℝ (f t) x v)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / (4 * (B * ‖v‖ ^ 2 + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let φ (s : ℝ) := (f s (x + δ • v) - f s x) / δ
  have hφ : ContinuousAt φ t := ((hc _).sub (hc _)).div_const _
  have hnear (s : ℝ) (hs : s ∈ I) : dist (φ s) (fderiv ℝ (f s) x v) ≤ ε / 4 := by
    have hh := uniform_taylor (hf s hs) hB (hb s hs) x (x + δ • v)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hδ.le,
      mul_pow] at hh
    rw [Real.dist_eq]
    change |(f s (x + δ • v) - f s x) / δ - fderiv ℝ (f s) x v| ≤ ε / 4
    rw [div_sub' hδ.ne', abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    have hδ' : δ * (B * ‖v‖ ^ 2 + 1) = ε / 4 := by
      dsimp only [δ]
      field_simp [show B * ‖v‖ ^ 2 + 1 ≠ 0 by positivity]
    rw [← hδ']
    rw [← Real.norm_eq_abs]
    exact hh.trans (by nlinarith only [sq_nonneg δ])
  filter_upwards [hI, Metric.tendsto_nhds.1 hφ.tendsto (ε / 2) (by positivity)] with s hs hφs
  have h₀ := hnear s hs
  have h₁ := hnear t ht
  have htr := dist_triangle (fderiv ℝ (f s) x v) (φ s) (fderiv ℝ (f t) x v)
  have htr' := dist_triangle (φ s) (φ t) (fderiv ℝ (f t) x v)
  rw [dist_comm (φ s) (fderiv ℝ (f s) x v)] at h₀
  linarith only [htr, htr', h₀, h₁, hφs]

/-- Chain rule along a time-dependent spatial path from separate time derivatives and uniform
spatial derivative bounds. -/
public theorem hasDerivAt_moving {f : ℝ → E → ℝ} {y : ℝ → E} {t D : ℝ} {v : E}
    {I : Set ℝ} (hI : I ∈ 𝓝 t) (ht : t ∈ I) (hc : ∀ x, ContinuousAt (fun s => f s x) t)
    (hf : ∀ s ∈ I, ContDiff ℝ 2 (f s)) {B₁ B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (h₁ : ∀ s ∈ I, ∀ x, ‖fderiv ℝ (f s) x‖ ≤ B₁)
    (h₂ : ∀ s ∈ I, ∀ x, ‖fderiv ℝ (fderiv ℝ (f s)) x‖ ≤ B₂)
    (hD : HasDerivAt (fun s => f s (y t)) D t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => f s (y s)) (D + fderiv ℝ (f t) (y t) v) t := by
  let x := y t
  let L (s : ℝ) := fderiv ℝ (f s) x
  let q (s : ℝ) := f s (y s) - f s x
  have hq₀ : q t = 0 := sub_self _
  have hy' := hy.tendsto_slope
  have hder : Tendsto (fun s => L s v) (𝓝[≠] t) (𝓝 (L t v)) :=
    (tendsto_spatial_direction hI ht hc hf hB₂ h₂ x v).mono_left nhdsWithin_le_nhds
  have hLip : Tendsto (fun s => L s (slope y t s) - L s v) (𝓝[≠] t) (𝓝 0) := by
    have hh : Tendsto (fun s => B₁ * ‖slope y t s - v‖) (𝓝[≠] t) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        (hy'.sub_const v).norm.const_mul B₁
    apply squeeze_zero_norm' _ hh
    filter_upwards [mem_nhdsWithin_of_mem_nhds hI] with s hs
    rw [← map_sub (L s)]
    exact ((L s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₁ s hs x) (norm_nonneg _))
  have hL : Tendsto (fun s => L s (slope y t s)) (𝓝[≠] t) (𝓝 (L t v)) := by
    simpa only [sub_add_cancel, zero_add] using hLip.add hder
  have hrem : Tendsto (fun s => slope q t s - L s (slope y t s)) (𝓝[≠] t) (𝓝 0) := by
    have hyc : Tendsto (fun s => ‖y s - x‖) (𝓝[≠] t) (𝓝 0) := by
      simpa only [x, sub_self, norm_zero] using
        ((hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub_const x).norm
    have hh : Tendsto (fun s => B₂ * ‖y s - x‖ * ‖slope y t s‖) (𝓝[≠] t) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hyc.const_mul B₂).mul hy'.norm
    apply squeeze_zero_norm' _ hh
    filter_upwards [mem_nhdsWithin_of_mem_nhds hI] with s hs
    have hTaylor := uniform_taylor (hf s hs) hB₂ (h₂ s hs) x (y s)
    rw [slope_def_field, slope_def_module, map_smul, smul_eq_mul, hq₀, sub_zero, div_eq_inv_mul,
      ← mul_sub, norm_mul, norm_smul]
    exact (mul_le_mul_of_nonneg_left hTaylor (norm_nonneg _)).trans_eq (by
      ring)
  have hhq : HasDerivAt q (L t v) t := by
    apply hasDerivAt_iff_tendsto_slope.2
    simpa only [sub_add_cancel, zero_add] using hrem.add hL
  have hEq : (fun s => f s (y s)) = (fun s => f s x) + q := funext fun s => by
    change f s (y s) = f s x + (f s (y s) - f s x)
    ring
  rw [hEq]
  exact hD.add hhq

end KPZ.Kernel
