module

public import Phi44Eps.Proofs.S18A.Stationary.Periodic
public import Phi44Eps.Defs.S1112.ContinuumKernels
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise
import Phi44Eps.Proofs.S1112.Free.Symbol
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The heat kernel and the window of a block have a shape

Paper `paper/phi44eps.tex`, lines 7777–7783: in units of `r` the kernel `v = K_R` and the kernel of `D_{r,R}`, `R = r e^K`, converge to `q_∞` and `𝒞_∞`, which depend on `α` and `K` only (`isShape_heat`, `isShape_window`). The input is the
local limit theorem for the heat kernel (`LocalLimit.exists_scaled_pointwise`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.FrozenLimit

/-- The heat kernel on `ℝ³` at the time `ℓ²`. -/
@[expose] noncomputable def gaussAt (ℓ : ℝ) (u : Space) : ℝ := (ℓ ^ 3)⁻¹ * spaceHeatKernel 1 (ℓ⁻¹ • u)

private noncomputable def amp : ℝ := (4 * Real.pi) ^ (-(3 / 2) : ℝ)

private theorem amp_pos : 0 < amp := by unfold amp; positivity

private theorem gauss_eq (u : Space) : spaceHeatKernel 1 u = amp * Real.exp (-(‖u‖ / 2) ^ 2) := by
  rw [spaceHeatKernel, amp]
  congr 2
  · ring_nf
  · ring

private theorem abs_exp_sq_sub_le (a b : ℝ) : |Real.exp (-(a / 2) ^ 2) - Real.exp (-(b / 2) ^ 2)| ≤ |a - b| := by
  have h (s : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-(s / 2) ^ 2)) (Real.exp (-(s / 2) ^ 2) * (-(s / 2))) s := by
    have h1 := ((hasDerivAt_pow 2 s).mul_const (-(1 / 4) : ℝ)).exp
    have e : (fun s : ℝ => Real.exp (-(s / 2) ^ 2)) = fun s => Real.exp (s ^ 2 * -(1 / 4)) := by
      funext s
      congr 1
      ring
    rw [e]
    refine h1.congr_deriv ?_
    rw [show -(s / 2) ^ 2 = s ^ 2 * -(1 / 4) by ring]
    push_cast
    ring
  have h2 (s : ℝ) : ‖Real.exp (-(s / 2) ^ 2) * (-(s / 2))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    have h3 := Real.add_one_le_exp ((s / 2) ^ 2)
    rw [abs_le]
    constructor <;> nlinarith only [h3, sq_nonneg (s / 2 - 1), sq_nonneg (s / 2 + 1)]
  have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (fun s _ => (h s).hasDerivWithinAt) (fun s _ => h2 s) convex_univ (mem_univ b) (mem_univ a)
  simpa only [one_mul, Real.norm_eq_abs] using h4

private theorem abs_gauss_sub_le (u v : Space) : |spaceHeatKernel 1 u - spaceHeatKernel 1 v| ≤ amp * ‖u - v‖ := by
  rw [gauss_eq, gauss_eq, ← mul_sub, abs_mul, abs_of_pos amp_pos]
  exact mul_le_mul_of_nonneg_left ((abs_exp_sq_sub_le _ _).trans (abs_norm_sub_norm_le u v)) amp_pos.le

private theorem gauss_le (u : Space) : spaceHeatKernel 1 u ≤ amp * Real.exp 1 * Real.exp (-‖u‖) := by
  rw [gauss_eq, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) amp_pos.le
  nlinarith only [sq_nonneg (‖u‖ / 2 - 1)]

private theorem gauss_nonneg (u : Space) : 0 ≤ spaceHeatKernel 1 u := by
  rw [gauss_eq]
  have := amp_pos
  positivity

private theorem scaledSite_mul {r ℓ : ℝ} (w : Site) : scaledSite (r * ℓ) w = ℓ⁻¹ • scaledSite r w := by
  rw [scaledSite, scaledSite, smul_smul, mul_inv, mul_comm]

private theorem inv_cube_le_one {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : (ℓ ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hℓ)

/-- The rate of decay at the scale `ℓ ≤ L`. -/
private theorem exp_scale_le {ℓ L : ℝ} (hℓ : 1 ≤ ℓ) (h : ℓ ≤ L) (u : Space) : Real.exp (-‖ℓ⁻¹ • u‖) ≤ Real.exp (-(L⁻¹ * ‖u‖)) := by
  have h0 : 0 < ℓ := one_pos.trans_le hℓ
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h0).le]
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (inv_anti₀ h0 h) (norm_nonneg u)))

private theorem gaussAt_nonneg {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (u : Space) : 0 ≤ gaussAt ℓ u := by
  have := gauss_nonneg (ℓ⁻¹ • u)
  unfold gaussAt
  positivity

private theorem gaussAt_le {ℓ L : ℝ} (hℓ : 1 ≤ ℓ) (h : ℓ ≤ L) (u : Space) : gaussAt ℓ u ≤ amp * Real.exp 1 * Real.exp (-(L⁻¹ * ‖u‖)) := by
  refine (mul_le_of_le_one_left (gauss_nonneg _) (inv_cube_le_one hℓ)).trans ((gauss_le _).trans ?_)
  have := amp_pos
  exact mul_le_mul_of_nonneg_left (exp_scale_le hℓ h u) (by positivity)

private theorem abs_gaussAt_sub_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (u v : Space) : |gaussAt ℓ u - gaussAt ℓ v| ≤ amp * ‖u - v‖ := by
  have h0 : 0 < ℓ := one_pos.trans_le hℓ
  rw [gaussAt, gaussAt, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_cube_le_one hℓ)).trans ((abs_gauss_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ amp_pos.le))
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 h0).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hℓ)

/-- The local limit theorem at the length `r ℓ`, in units of `r`. -/
private theorem exists_local_limit : ∃ C : ℝ, 0 < C ∧ ∀ r ℓ L : ℝ, 1 ≤ r → 1 ≤ ℓ → ℓ ≤ L → ∀ w : Site,
    |r ^ 3 * smoothingKernel (r * ℓ) w - gaussAt ℓ (scaledSite r w)| ≤ C * r⁻¹ ^ 2 * Real.exp (-(L⁻¹ * ‖scaledSite r w‖)) := by
  obtain ⟨C, hC, h⟩ := LocalLimit.exists_scaled_pointwise
  refine ⟨C, hC, fun r ℓ L hr hℓ hL w => ?_⟩
  have h0 : 0 < ℓ := one_pos.trans_le hℓ
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 := h (r * ℓ) (one_le_mul_of_one_le_of_one_le hr hℓ) w
  rw [scaledSite_mul] at h1
  have e : r ^ 3 * smoothingKernel (r * ℓ) w - gaussAt ℓ (scaledSite r w) = (ℓ ^ 3)⁻¹ * ((r * ℓ) ^ 3 * smoothingKernel (r * ℓ) w - spaceHeatKernel 1 (ℓ⁻¹ • scaledSite r w)) := by
    rw [gaussAt]
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_cube_le_one hℓ)).trans (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC.le) (exp_scale_le hℓ hL _) (Real.exp_pos _).le (by positivity)))
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr0 (le_mul_of_one_le_right hr0.le hℓ)) 2

private theorem eventually_small (A : ℝ) {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ r : ℝ in atTop, A * r⁻¹ ^ 2 ≤ τ := by
  have h : Tendsto (fun r : ℝ => A * r⁻¹ ^ 2) atTop (𝓝 (A * 0 ^ 2)) := (tendsto_inv_atTop_zero.pow 2).const_mul A
  rw [zero_pow two_ne_zero, mul_zero] at h
  exact h.eventually_le_const hτ

/-- **The shape of `v = K_R`**, `R = r ℓ`. -/
theorem isShape_heat {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : IsShape ℓ⁻¹ (fun r w => smoothingKernel (r * ℓ) w) (gaussAt ℓ) := by
  obtain ⟨C, hC, h⟩ := exists_local_limit
  refine ⟨inv_pos.2 (one_pos.trans_le hℓ), ?_, ⟨amp * Real.exp 1, by have := amp_pos; positivity, fun u => ?_⟩, fun τ hτ => ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := amp.toNNReal) fun u v => ?_).uniformContinuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ amp_pos.le]
    exact abs_gaussAt_sub_le hℓ u v
  · rw [abs_of_nonneg (gaussAt_nonneg hℓ u)]
    exact gaussAt_le hℓ le_rfl u
  · filter_upwards [eventually_small C hτ, eventually_ge_atTop 1] with r h1 hr w
    exact (h r ℓ ℓ hr hℓ le_rfl w).trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)

/-- The kernel of `D_{r,R}` in units of `r`, for `R = r ℓ`. -/
@[expose] noncomputable def windowShape (ε ℓ : ℝ) (u : Space) : ℝ := subordConst ε * ∫ τ in (1 : ℝ)..ℓ ^ 2, gaussAt √τ u * τ ^ (-1 - alphaExp ε / 2)

private theorem intervalIntegrable_heat {ε r ℓ : ℝ} (hℓ : 1 ≤ ℓ) (w : Site) :
    IntervalIntegrable (fun τ => smoothingKernel (r * √τ) w * τ ^ (-1 - alphaExp ε / 2)) volume 1 (ℓ ^ 2) := by
  refine ContinuousOn.intervalIntegrable fun τ hτ => ContinuousAt.continuousWithinAt ?_
  rw [uIcc_of_le (one_le_pow₀ hℓ)] at hτ
  have h0 : τ ≠ 0 := (one_pos.trans_le hτ.1).ne'
  refine ContinuousAt.mul ?_ (Real.continuousAt_rpow_const _ _ (.inl h0))
  exact ((Kernels.continuous_heatKernel w).comp (by fun_prop : Continuous fun τ : ℝ => (r * √τ) ^ 2)).continuousAt

private theorem intervalIntegrable_gauss {ε ℓ : ℝ} (hℓ : 1 ≤ ℓ) (u : Space) : IntervalIntegrable (fun τ => gaussAt √τ u * τ ^ (-1 - alphaExp ε / 2)) volume 1 (ℓ ^ 2) := by
  refine ContinuousOn.intervalIntegrable fun τ hτ => ContinuousAt.continuousWithinAt ?_
  rw [uIcc_of_le (one_le_pow₀ hℓ)] at hτ
  have h0 : 0 < τ := one_pos.trans_le hτ.1
  have h1 : √τ ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  refine ContinuousAt.mul ?_ (Real.continuousAt_rpow_const _ _ (.inl h0.ne'))
  have h2 : ContinuousAt (fun τ : ℝ => (√τ)⁻¹) τ := Real.continuous_sqrt.continuousAt.inv₀ h1
  have h3 : ContinuousAt (fun τ : ℝ => ((√τ) ^ 3)⁻¹) τ := (Real.continuous_sqrt.pow 3).continuousAt.inv₀ (pow_ne_zero 3 h1)
  exact h3.mul (KernelNorm.continuous_heatKernel.continuousAt.comp (h2.smul continuousAt_const))

/-- An average over the scales `√τ ∈ [1,ℓ]`. -/
private theorem abs_integral_scale_le {ε ℓ : ℝ} (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ) {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ ℓ' : ℝ, 1 ≤ ℓ' → ℓ' ≤ ℓ → |f ℓ'| ≤ B) :
    |∫ τ in (1 : ℝ)..ℓ ^ 2, f √τ * τ ^ (-1 - alphaExp ε / 2)| ≤ B * ℓ ^ 2 := by
  have h1 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := ℓ ^ 2) (C := B) (f := fun τ => f √τ * τ ^ (-1 - alphaExp ε / 2)) fun τ hτ => by
    rw [uIoc_of_le h1] at hτ
    have h3 : 1 ≤ √τ := Real.one_le_sqrt.2 hτ.1.le
    have h4 : √τ ≤ ℓ := (Real.sqrt_le_left (by linarith only [hℓ])).2 hτ.2
    have h5 : τ ^ (-1 - alphaExp ε / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ.1.le (by rw [alphaExp]; linarith only [hε])
    have h6 : 0 ≤ τ ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg (by linarith only [hτ.1]) _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h6]
    exact (mul_le_mul (h _ h3 h4) h5 h6 hB).trans_eq (mul_one B)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hB)

/-- The kernel of `D_{r,R}` as an average over scales. -/
private theorem window_eq {ε r ℓ : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (w : Site) :
    r ^ alphaExp ε * (cutKernel ε r w - cutKernel ε (r * ℓ) w) = subordConst ε * ∫ τ in (1 : ℝ)..ℓ ^ 2, smoothingKernel (r * √τ) w * τ ^ (-1 - alphaExp ε / 2) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hle : r ^ 2 ≤ (r * ℓ) ^ 2 := pow_le_pow_left₀ hr.le (le_mul_of_one_le_right hr.le hℓ) 2
  have hi : IntegrableOn (fun t => heatKernel t w * t ^ (-1 - alphaExp ε / 2)) (Ioi (r ^ 2)) := by
    refine (integrableOn_Ioi_rpow_of_lt (show -1 - alphaExp ε / 2 < -1 by rw [alphaExp]; linarith only [hε]) hr2).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ContinuousAt.continuousWithinAt ?_) measurableSet_Ioi
      exact (Kernels.continuous_heatKernel w).continuousAt.mul (Real.continuousAt_rpow_const _ _ (.inl (hr2.trans ht).ne'))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have h0 : 0 ≤ t := (hr2.trans ht).le
      rw [norm_mul, Real.norm_of_nonneg (Kernels.heatKernel_nonneg h0 w), Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg h0 _) (Kernels.heatKernel_le_one h0 w)
  have h1 : cutKernel ε r w - cutKernel ε (r * ℓ) w = subordConst ε * ∫ t in (r ^ 2)..(r * ℓ) ^ 2, heatKernel t w * t ^ (-1 - alphaExp ε / 2) := by
    rw [cutKernel, cutKernel, ← mul_sub, intervalIntegral.integral_of_le hle, ← Ioc_union_Ioi_eq_Ioi hle,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hle)), add_sub_cancel_right]
  have h2 := intervalIntegral.integral_comp_mul_left (a := 1) (b := ℓ ^ 2) (fun t => heatKernel t w * t ^ (-1 - alphaExp ε / 2)) hr2.ne'
  rw [mul_one, ← mul_pow, smul_eq_mul] at h2
  have h3 : ∫ t in (r ^ 2)..(r * ℓ) ^ 2, heatKernel t w * t ^ (-1 - alphaExp ε / 2) = r ^ 2 * ∫ τ in (1 : ℝ)..ℓ ^ 2, heatKernel (r ^ 2 * τ) w * (r ^ 2 * τ) ^ (-1 - alphaExp ε / 2) := by
    rw [h2]
    field_simp
  have h4 : ∫ τ in (1 : ℝ)..ℓ ^ 2, heatKernel (r ^ 2 * τ) w * (r ^ 2 * τ) ^ (-1 - alphaExp ε / 2) =
      (r ^ 2) ^ (-1 - alphaExp ε / 2) * ∫ τ in (1 : ℝ)..ℓ ^ 2, smoothingKernel (r * √τ) w * τ ^ (-1 - alphaExp ε / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (one_le_pow₀ hℓ)] at hτ
    have h0 : 0 ≤ τ := zero_le_one.trans hτ.1
    rw [Real.mul_rpow hr2.le h0, smoothingKernel, mul_pow, Real.sq_sqrt h0]
    ring
  have h5 : r ^ alphaExp ε * (r ^ 2 * (r ^ 2) ^ (-1 - alphaExp ε / 2)) = 1 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr]
    refine (congrArg (r ^ ·) ?_).trans (Real.rpow_zero r)
    push_cast
    ring
  rw [h1, h3, h4]
  linear_combination (subordConst ε * ∫ τ in (1 : ℝ)..ℓ ^ 2, smoothingKernel (r * √τ) w * τ ^ (-1 - alphaExp ε / 2)) * h5

/-- **The shape of the window** `D_{r,R}`, `R = r ℓ`. -/
theorem isShape_window {ε ℓ : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) :
    IsShape ℓ⁻¹ (fun r w => r ^ alphaExp ε * (cutKernel ε r w - cutKernel ε (r * ℓ) w)) (windowShape ε ℓ) := by
  obtain ⟨C, hC, h⟩ := exists_local_limit
  have hs : 0 < subordConst ε := FreeField.subordConst_pos hε.1 (by linarith only [hε.2])
  have ha := amp_pos
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  refine ⟨inv_pos.2 hℓ0, ?_, ⟨subordConst ε * (amp * Real.exp 1 * ℓ ^ 2), by positivity, fun u => ?_⟩, fun τ hτ => ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := (subordConst ε * (amp * ℓ ^ 2)).toNNReal) fun u v => ?_).uniformContinuous
    rw [Real.dist_eq, dist_eq_norm, windowShape, windowShape, ← mul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_gauss hℓ u) (intervalIntegrable_gauss hℓ v), abs_mul, abs_of_pos hs]
    have h1 := abs_integral_scale_le hε.1 hℓ (f := fun ℓ' => gaussAt ℓ' u - gaussAt ℓ' v) (B := amp * ‖u - v‖) (by positivity) fun ℓ' h2 _ => abs_gaussAt_sub_le h2 u v
    simp only [sub_mul] at h1
    refine (mul_le_mul_of_nonneg_left h1 hs.le).trans_eq ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  · rw [windowShape, abs_mul, abs_of_pos hs]
    have h1 := abs_integral_scale_le hε.1 hℓ (f := fun ℓ' => gaussAt ℓ' u) (B := amp * Real.exp 1 * Real.exp (-(ℓ⁻¹ * ‖u‖))) (by positivity) fun ℓ' h2 h3 => by
      rw [abs_of_nonneg (gaussAt_nonneg h2 u)]
      exact gaussAt_le h2 h3 u
    exact (mul_le_mul_of_nonneg_left h1 hs.le).trans_eq (by ring)
  · filter_upwards [eventually_small (subordConst ε * (C * ℓ ^ 2)) hτ, eventually_ge_atTop 1] with r h1 hr w
    have hr0 : 0 < r := one_pos.trans_le hr
    have e : r ^ 3 * (r ^ alphaExp ε * (cutKernel ε r w - cutKernel ε (r * ℓ) w)) - windowShape ε ℓ (scaledSite r w) =
        subordConst ε * ∫ τ in (1 : ℝ)..ℓ ^ 2, (r ^ 3 * smoothingKernel (r * √τ) w - gaussAt √τ (scaledSite r w)) * τ ^ (-1 - alphaExp ε / 2) := by
      rw [window_eq hε.1 hr0 hℓ, windowShape]
      simp only [sub_mul, mul_assoc]
      rw [intervalIntegral.integral_sub ((intervalIntegrable_heat hℓ w).const_mul (r ^ 3)) (intervalIntegrable_gauss hℓ _), intervalIntegral.integral_const_mul]
      ring
    rw [e, abs_mul, abs_of_pos hs]
    have h2 := abs_integral_scale_le hε.1 hℓ (f := fun ℓ' => r ^ 3 * smoothingKernel (r * ℓ') w - gaussAt ℓ' (scaledSite r w)) (B := C * r⁻¹ ^ 2 * Real.exp (-(ℓ⁻¹ * ‖scaledSite r w‖))) (by positivity)
      fun ℓ' h3 h4 => h r ℓ' ℓ hr h3 h4 w
    refine (mul_le_mul_of_nonneg_left h2 hs.le).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))
    ring

/-- The kernel `K_R` of the torus is the periodic sum of that of the lattice. -/
theorem folds_heat (n : ℕ) [NeZero n] (R : ℝ) : Folds n (smoothingKernel R) (torusSmoothingKernel n R) := fun x => Kernels.hasSum_torusHeatKernel n (sq_nonneg R) x

/-- The kernel of `D_{r,R}` on the torus is the periodic sum of that of the lattice. -/
theorem folds_window (n : ℕ) [NeZero n] {ε r R : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) (hR : 0 < R) (a : ℝ) :
    Folds n (fun w => a * (cutKernel ε r w - cutKernel ε R w)) fun x => a * (torusCutKernel n ε r x - torusCutKernel n ε R x) := fun x => by
  have hε1 : ε < 1 := by linarith only [hε.2]
  have h : Folds n (fun w => cutKernel ε r w - cutKernel ε R w) fun x => torusCutKernel n ε r x - torusCutKernel n ε R x :=
    Folds.sub (fun x => Periodisation.hasSum_torusCutKernel n hε.1 hε1 hr x) fun x => Periodisation.hasSum_torusCutKernel n hε.1 hε1 hR x
  refine ((h x).mul_left a).congr_fun fun w => ?_
  split_ifs <;> simp

end Phi44Eps.Proofs.FrozenLimit
