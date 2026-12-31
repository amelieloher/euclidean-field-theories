module

public import KPZ.Proofs.Sec11.Kernels.Confinement
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.PathEvents.Laplace
import Mathlib.Analysis.Normed.Module.Convex

/-! Convexity, Laplace bounds and attainment for the rescaled cut. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

private theorem rescale_convex (W : KernelScale Cw) {s t : ℝ}
    (ht : 0 < W.T) (hst : W.T * s + 2 ≤ W.T * t) (ω : W.Ω) :
    ConvexOn ℝ univ fun z : Plane × Plane =>
      W.landscape η s t z.1 z.2 ω + W.T / 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  obtain ⟨_, _, hc, _⟩ :=
    Foundations.twoEndedConvex η W.d W.v W.side W.window.d_pos W.window.v_pos.le
      (cutoff_le_side W) W.Ω W.P W.ξ W.white.toIsWhiteNoise _ _ hst
  let R := W.radius η
  let A := W.size η W.T
  let v := velocity η W.d W.v W.Pp W.ξp * (W.T * (t - s))
  let H := fun z : Plane × Plane => freeHeight η W.d W.v W.ξ (W.T * s) (W.T * t) z.1 z.2 ω +
    (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2
  have hd : ConvexOn ℝ univ H := hc ω
  let L : (Plane × Plane) →ₗ[ℝ] (Plane × Plane) := R • LinearMap.id
  have hL : ConvexOn ℝ univ (H ∘ L) := by simpa only [preimage_univ] using hd.comp_linearMap L
  have hf := ((hL.add_const (-v)).smul (inv_nonneg.2 (size_pos W η W.T).le))
  convert hf using 1
  funext z
  change _ = A⁻¹ * (H (R • z) + -v)
  change (freeHeight η W.d W.v W.ξ (W.T * s) (W.T * t) (R • z.1) (R • z.2) ω - v) / A +
      W.T / 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) =
    A⁻¹ * (freeHeight η W.d W.v W.ξ (W.T * s) (W.T * t) (R • z.1) (R • z.2) ω +
      (‖R • z.1‖ ^ 2 + ‖R • z.2‖ ^ 2) / 2 + -v)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (radius_pos W η ht), mul_pow, mul_pow]
  rw [show R ^ 2 = W.T * A from radius_sq W η ht.le]
  have hA : A ≠ 0 := (size_pos W η W.T).ne'
  field_simp [hA]
  ring

public theorem endpoint_semiconvex (W : KernelScale Cw) {s t : ℝ}
    (ht : 0 < W.T) (hst : W.T * s + 2 ≤ W.T * t) (ω : W.Ω) :
    ConvexOn ℝ univ fun z : Plane × Plane =>
      W.landscape η s t z.1 z.2 ω + W.T * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  have hq : ConvexOn ℝ (univ : Set Plane) (fun x => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have h₁ := hq.comp_linearMap (LinearMap.fst ℝ Plane Plane)
  have h₂ := hq.comp_linearMap (LinearMap.snd ℝ Plane Plane)
  simp only [preimage_univ] at h₁ h₂
  have h := (rescale_convex (η := η) W ht hst ω).add
    ((h₁.add h₂).smul (show 0 ≤ W.T / 2 by positivity))
  convert h using 1
  funext z
  change _ = _ + W.T / 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  ring

private theorem cut_semiconvex (W : KernelScale Cw) {s u t : ℝ}
    (ht : 0 < W.T) (hsu : W.T * s + 2 ≤ W.T * u) (hut : W.T * u + 2 ≤ W.T * t)
    (ω : W.Ω) (x y : Plane) :
    ConvexOn ℝ univ fun z =>
      W.landscape η s u x z ω + W.landscape η u t z y ω + 2 * W.T * ‖z‖ ^ 2 := by
  let U : Plane →ᵃ[ℝ] Plane × Plane := (AffineMap.const ℝ Plane x).prod (AffineMap.id ℝ Plane)
  let V : Plane →ᵃ[ℝ] Plane × Plane := (AffineMap.id ℝ Plane).prod (AffineMap.const ℝ Plane y)
  have hl := (endpoint_semiconvex (η := η) W ht hsu ω).comp_affineMap U
  have hr := (endpoint_semiconvex (η := η) W ht hut ω).comp_affineMap V
  simp only [preimage_univ] at hl hr
  have h := (hl.add hr).add_const (-W.T * (‖x‖ ^ 2 + ‖y‖ ^ 2))
  convert h using 1
  funext z
  change _ = (W.landscape η s u x z ω + W.T * (‖x‖ ^ 2 + ‖z‖ ^ 2)) +
    (W.landscape η u t z y ω + W.T * (‖z‖ ^ 2 + ‖y‖ ^ 2)) + (-W.T * (‖x‖ ^ 2 + ‖y‖ ^ 2))
  ring

public theorem cut_laplace (W : KernelScale Cw) {s u t M V α : ℝ} {ω : W.Ω}
    (hT : 0 < W.T) (hsu : W.T * s + 2 ≤ W.T * u) (hut : W.T * u + 2 ≤ W.T * t)
    (hM : 1 ≤ M) (hV : 0 ≤ V) (hα : α ≤ 1)
    (h₁ : weightedGain α (fun x z => W.gain η s u x z ω) ≤ ENNReal.ofReal V)
    (h₂ : weightedGain α (fun z y => W.gain η u t z y ω) ≤ ENNReal.ofReal V)
    {x y : Plane} (hx : ‖x‖ < M) (hy : ‖y‖ < M) :
    let a := u - s
    let b := t - u
    let κ := (a + b) / (2 * a * b)
    let N := 1 + 20 * (t - s) * M * V
    let f := fun z => W.landscape η s u x z ω + W.landscape η u t z y ω
    let F := ⨆ z, f z
    let A := W.size η W.T
    let r := W.radius η
    let J := ∫ z, Real.exp (A * f z)
    IsAttainedMax f F ∧ (∀ z, f z = F → ‖z‖ < M + N) ∧
      Integrable (fun z => Real.exp (A * f z)) ∧ 0 < J ∧
      -1 / A ≤ Real.log (r ^ 2 * J) / A - F ∧
      Real.log (r ^ 2 * J) / A - F ≤ Real.log (Real.pi * r ^ 2 * (N ^ 2 + 1 / (A * (κ / 2)))) / A := by
  have hs : s < u := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h hT.le]
  have ht : u < t := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h hT.le]
  let a := u - s
  let b := t - u
  let κ := (a + b) / (2 * a * b)
  let N := 1 + 20 * (t - s) * M * V
  let w := x + (a / (a + b)) • (y - x)
  let f := fun z => W.landscape η s u x z ω + W.landscape η u t z y ω
  obtain ⟨hw, hκ, hN, hf⟩ := cut_confinement W hs ht hM hV hα h₁ h₂ hx hy
  obtain ⟨hi, hj, z₀, hz₀, hlo, hhi⟩ :=
    Foundations.semiconvexLaplace W.T (W.size η W.T) (W.radius η) (κ / 2) N
      hT (size_pos W η _) (radius_pos W η hT) (radius_sq W η hT.le)
      (by change 0 < κ at hκ; positivity) hN f w (cut_semiconvex W hT hsu hut ω x y) hf
  have hmax : (⨆ z, f z) = f z₀ := IsGreatest.csSup_eq
    ⟨mem_range_self _, forall_mem_range.mpr hz₀⟩
  have hconf (z : Plane) (hz : f z = f z₀) : ‖z‖ < M + N := by
    have hh : ‖z - w‖ < N := by
      by_contra! hc
      have hh := hf z hc
      have hR : 0 < ‖z - w‖ := zero_lt_one.trans_le (hN.trans hc)
      have hp : 0 < (κ / 2) * ‖z - w‖ ^ 2 := by change 0 < κ at hκ; positivity
      change f z ≤ f w - (κ / 2) * ‖z - w‖ ^ 2 at hh
      linarith [hz₀ w]
    calc
      ‖z‖ = ‖(z - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ < M + N := by linarith [show ‖w‖ < M from hw]
  change IsAttainedMax f (⨆ z, f z) ∧ _
  dsimp only
  rw [show (⨆ z, W.landscape η s u x z ω + W.landscape η u t z y ω) = f z₀ from hmax]
  exact ⟨⟨hz₀, z₀, rfl⟩, hconf, hi, hj, hlo, hhi⟩

end KPZ.KernelEstimates
