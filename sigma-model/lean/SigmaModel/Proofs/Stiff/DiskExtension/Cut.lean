module

public import SigmaModel.Defs.Stiff.Potential
public import SigmaModel.Proofs.Stiff.DiskExtension.Calculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The coordinate truncation (P2:L2789–2796)

`cutCoord χ τ` is smooth, has values in the ball of radius `τ/16`, is the identity on the ball
of radius `τ/32`, and its derivatives of orders one and two are bounded by `M` and `M/τ`.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Filter Compact Stiff
open scoped Topology

variable {d : ℕ} (χ : PassProfile (1/32) (1/16))

theorem cut_eq_self {τ : ℝ} (hτ : 0 < τ) {w : Amb d} (hw : ‖w‖ ≤ τ / 32) :
    cutCoord χ τ w = w := by
  have h : ‖w‖ / τ ≤ 1 / 32 := by
    rw [div_le_iff₀ hτ]
    linarith
  rw [cutCoord, χ.one _ h, one_smul]

theorem cut_eq_zero {τ : ℝ} (hτ : 0 < τ) {w : Amb d} (hw : τ / 16 ≤ ‖w‖) :
    cutCoord χ τ w = 0 := by
  have h : 1 / 16 ≤ ‖w‖ / τ := by
    rw [le_div_iff₀ hτ]
    linarith
  rw [cutCoord, χ.zero _ h, zero_smul]

theorem norm_cut_le {τ : ℝ} (hτ : 0 < τ) (w : Amb d) : ‖cutCoord χ τ w‖ ≤ τ / 16 := by
  by_cases hw : τ / 16 ≤ ‖w‖
  · rw [cut_eq_zero χ hτ hw, norm_zero]
    positivity
  · have h := χ.bounds (‖w‖ / τ)
    rw [cutCoord, norm_smul, Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (le_of_not_ge hw)

private theorem contDiff_cut_one : ContDiff ℝ (⊤ : ℕ∞) (cutCoord (d := d) χ 1) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · have h : cutCoord (d := d) χ 1 =ᶠ[𝓝 w] id := by
      have hs : ∀ᶠ v : Amb d in 𝓝 w, ‖v‖ < 1 / 32 :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [hw])
      filter_upwards [hs] with v hv
      exact cut_eq_self χ one_pos hv.le
    exact contDiffAt_id.congr_of_eventuallyEq h
  · unfold cutCoord
    have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Amb d => ‖v‖ / 1) w :=
      (contDiffAt_id.norm ℝ hw).div_const _
    exact (χ.smooth.contDiffAt.comp w hn).smul contDiffAt_id

private theorem cut_scale {τ : ℝ} (hτ : 0 < τ) (w : Amb d) :
    cutCoord χ τ w = τ • cutCoord χ 1 (τ⁻¹ • w) := by
  unfold cutCoord
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), smul_comm τ,
    smul_inv_smul₀ hτ.ne', div_one, inv_mul_eq_div]

private theorem cut_scale_fun {τ : ℝ} (hτ : 0 < τ) :
    cutCoord (d := d) χ τ =
      fun w => (τ • ContinuousLinearMap.id ℝ (Amb d)) (cutCoord χ 1 ((τ⁻¹ •
        ContinuousLinearMap.id ℝ (Amb d)) w)) := by
  funext w
  exact cut_scale χ hτ w

theorem contDiff_cut {τ : ℝ} (hτ : 0 < τ) : ContDiff ℝ (⊤ : ℕ∞) (cutCoord (d := d) χ τ) := by
  rw [cut_scale_fun χ hτ]
  exact (τ • ContinuousLinearMap.id ℝ (Amb d)).contDiff.comp ((contDiff_cut_one χ).comp
    (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)).contDiff)

theorem hasCompactSupport_cut {τ : ℝ} (hτ : 0 < τ) : HasCompactSupport (cutCoord (d := d) χ τ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (τ / 16)) fun w hw => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    exact cut_eq_zero χ hτ hw.le

theorem contDiffAt_cut {τ : ℝ} (hτ : 0 < τ) (w : Amb d) {n : ℕ∞} :
    ContDiffAt ℝ n (cutCoord (d := d) χ τ) w :=
  ((contDiff_cut χ hτ).of_le (by exact_mod_cast le_top)).contDiffAt

private theorem fderiv_cut {τ : ℝ} (hτ : 0 < τ) (w a : Amb d) :
    fderiv ℝ (cutCoord χ τ) w a = fderiv ℝ (cutCoord χ 1) (τ⁻¹ • w) a := by
  have h1 := (contDiff_cut_one (d := d) χ).differentiable (by simp) (τ⁻¹ • w)
  have hi : HasFDerivAt (fun v : Amb d => τ⁻¹ • v) (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)) w :=
    (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)).hasFDerivAt
  have h := (HasFDerivAt.comp w (g := cutCoord χ 1) h1.hasFDerivAt hi).const_smul τ
  have he : cutCoord (d := d) χ τ = τ • (cutCoord χ 1 ∘ fun v => τ⁻¹ • v) :=
    funext fun v => cut_scale χ hτ v
  rw [he, h.fderiv]
  simp [hτ.ne']

private theorem hess_cut {τ : ℝ} (hτ : 0 < τ) (w a b : Amb d) :
    hess (cutCoord χ τ) w a b = τ⁻¹ • hess (cutCoord χ 1) (τ⁻¹ • w) a b := by
  have h2 : ContDiffAt ℝ 2 (cutCoord (d := d) χ 1) (τ⁻¹ • w) :=
    contDiffAt_cut χ one_pos _ (n := 2)
  have he : (fun v => fderiv ℝ (cutCoord (d := d) χ τ) v b) =
      fun v => fderiv ℝ (cutCoord χ 1) (τ⁻¹ • v) b := funext fun v => fderiv_cut χ hτ v b
  rw [hess_eq_fderiv (contDiffAt_cut χ hτ w (n := 2)), hess_eq_fderiv h2, he]
  have hg : DifferentiableAt ℝ (fun v => fderiv ℝ (cutCoord (d := d) χ 1) v b) (τ⁻¹ • w) :=
    (differentiableAt_fderiv h2).clm_apply (differentiableAt_const b)
  have hi : HasFDerivAt (fun v : Amb d => τ⁻¹ • v) (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)) w :=
    (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)).hasFDerivAt
  have h := HasFDerivAt.comp w (g := fun v => fderiv ℝ (cutCoord (d := d) χ 1) v b)
    hg.hasFDerivAt hi
  change fderiv ℝ ((fun v => fderiv ℝ (cutCoord (d := d) χ 1) v b) ∘ fun v => τ⁻¹ • v) w a = _
  rw [h.fderiv]
  simp

private theorem exists_bound_fderiv_cut :
    ∃ A : ℝ, ∀ w a : Amb d, ‖a‖ ≤ 1 → ‖fderiv ℝ (cutCoord χ 1) w a‖ ≤ A := by
  have hs : ContDiff ℝ 2 (cutCoord (d := d) χ 1) :=
    (contDiff_cut_one χ).of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : Continuous (fderiv ℝ (cutCoord (d := d) χ 1)) :=
    hs.continuous_fderiv (by norm_num)
  have hc : HasCompactSupport (fderiv ℝ (cutCoord (d := d) χ 1)) :=
    (hasCompactSupport_cut (d := d) χ one_pos).fderiv ℝ
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous h1
  refine ⟨A, fun w a ha => ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA w)
  exact (ContinuousLinearMap.le_opNorm _ a).trans
    ((mul_le_mul (hA w) ha (norm_nonneg _) hA0).trans_eq (mul_one A))

private theorem exists_bound_hess_cut :
    ∃ B : ℝ, ∀ w a b : Amb d, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖hess (cutCoord χ 1) w a b‖ ≤ B := by
  have hc := hasCompactSupport_cut (d := d) χ one_pos
  obtain ⟨B, hB⟩ := (hc.iteratedFDeriv 2).exists_bound_of_continuous
    ((contDiff_cut_one χ).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  refine ⟨B, fun w a b ha hb => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB w)
  have he : iteratedFDeriv ℝ 2 (cutCoord (d := d) χ 1) w ![a, b] = hess (cutCoord χ 1) w a b := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [← he]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [Fin.prod_univ_two]
  have hab : ‖a‖ * ‖b‖ ≤ 1 := (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul (hB w) hab (by positivity) hB0).trans_eq (mul_one B)

/-- The bounds for the derivatives of the truncation, uniform in `τ`. -/
theorem cut_derivative_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ τ : ℝ, 0 < τ → ∀ w a b : Amb d, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖fderiv ℝ (cutCoord χ τ) w a‖ ≤ M ∧ ‖hess (cutCoord χ τ) w a b‖ ≤ M / τ := by
  obtain ⟨A, hA⟩ := exists_bound_fderiv_cut (d := d) χ
  obtain ⟨B, hB⟩ := exists_bound_hess_cut (d := d) χ
  refine ⟨|A| + |B| + 1, by positivity, fun τ hτ w a b ha hb => ⟨?_, ?_⟩⟩
  · rw [fderiv_cut χ hτ]
    refine (hA _ a ha).trans ?_
    linarith [le_abs_self A, abs_nonneg B]
  · rw [hess_cut χ hτ, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hτ.le)
    refine (hB _ a b ha hb).trans ?_
    linarith [le_abs_self B, abs_nonneg A]

end SigmaModel.CentreDiskExtension
