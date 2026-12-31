module

public import YMFlow.M3.Proofs.Compare.Tv7
public import YMFlow.Lib.Misc.RS1
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# l.compare: the weights of the commutators with the cutoff (Steps 2 and 4)

`thA`: `χ_R(e - z) - χ_R(x - z)`, at most `L R⁻¹(1 + δ)`. `thB`: the same less `∇χ_R(y - z)·(e - x)`, at most `L R⁻²(1 + δ)²`. Both vanish outside the
annulus `R ≤ |v| ≤ 2R` up to the spreads.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open scoped ContDiff

variable {b : ℕ} {χ : ℝ → ℝ}

theorem chiR_scale (R : ℝ) : chiR χ R = fun y => chiR χ 1 (R⁻¹ • y) := funext fun y => by
  simp only [chiR, YMFlow.Lib.Misc.esq_smul, one_pow, div_one]
  congr 1
  rw [inv_pow, div_eq_mul_inv, mul_comm]

theorem contDiff_chiR (hχ : IsCutoff χ) (R : ℝ) : ContDiff ℝ ∞ (chiR χ R) :=
  hχ.1.comp ((ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2).div_const _)

/-- The gradient of `χ_R`. -/
@[expose] def dchi (χ : ℝ → ℝ) (R : ℝ) (y : Dir → ℝ) : (Dir → ℝ) →L[ℝ] ℝ := fderiv ℝ (chiR χ R) y

theorem dchi_inner (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {y : Dir → ℝ} (h : enorm4 y < R) : dchi χ R y = 0 := by
  have : chiR χ R =ᶠ[nhds y] fun _ => 1 := by
    filter_upwards [Lib.Misc.continuous_enorm4.continuousAt.eventually (gt_mem_nhds h)] with z hz using YMFlow.Lib.Misc.chiR_one hχ hR hz.le
  rw [dchi, this.fderiv_eq, fderiv_fun_const]; rfl

theorem dchi_outer (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {y : Dir → ℝ} (h : 2 * R < enorm4 y) : dchi χ R y = 0 := by
  have : chiR χ R =ᶠ[nhds y] fun _ => 0 := by
    filter_upwards [Lib.Misc.continuous_enorm4.continuousAt.eventually (lt_mem_nhds h)] with z hz using YMFlow.Lib.Misc.chiR_zero hχ hR hz.le
  rw [dchi, this.fderiv_eq, fderiv_fun_const]; rfl

theorem dchi_scale (hχ : IsCutoff χ) (R : ℝ) (y : Dir → ℝ) : dchi χ R y = R⁻¹ • dchi χ 1 (R⁻¹ • y) := by
  have hd : DifferentiableAt ℝ (chiR χ 1) (R⁻¹ • y) := (contDiff_chiR hχ 1).differentiable (by simp) _
  have h1 : HasFDerivAt (fun y : Dir → ℝ => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ (Dir → ℝ)) y := (hasFDerivAt_id y).const_smul R⁻¹
  have h2 := hd.hasFDerivAt.comp y h1
  unfold dchi
  rw [chiR_scale R]
  refine h2.fderiv.trans ?_
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

/-- **The gradient of `χ_R` is Lipschitz** with the constant `L R⁻²`, and at most `L R⁻¹`. -/
theorem dchi_lip (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 0 < R → ∀ y y' : Dir → ℝ,
    ‖dchi χ R y - dchi χ R y'‖ ≤ L * R⁻¹ ^ 2 * ‖y - y'‖ := by
  have hc : HasCompactSupport (dchi χ 1) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Dir → ℝ) 2) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    push Not at h
    refine hy (dchi_outer hχ one_pos ?_)
    linarith [Lib.Poly.norm_le_enorm4 y]
  have hs : ContDiff ℝ 1 (dchi χ 1) := ((contDiff_chiR hχ 1).of_le (m := (((2 : ℕ) : ℕ∞) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := hs.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  refine ⟨L, L.2, fun R hR y y' => ?_⟩
  have e : dchi χ R y - dchi χ R y' = R⁻¹ • (dchi χ 1 (R⁻¹ • y) - dchi χ 1 (R⁻¹ • y')) := by
    rw [dchi_scale hχ R y, dchi_scale hχ R y']; exact (smul_sub _ _ _).symm
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  have h1 := hL.norm_sub_le (R⁻¹ • y) (R⁻¹ • y')
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)] at h1
  calc R⁻¹ * ‖dchi χ 1 (R⁻¹ • y) - dchi χ 1 (R⁻¹ • y')‖ ≤ R⁻¹ * (L * (R⁻¹ * ‖y - y'‖)) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 hR).le
    _ = _ := by ring

/-- **The second order remainder.** -/
theorem chiR_taylor (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 0 < R → ∀ (a a' y : Dir → ℝ) (ρ : ℝ), ‖a - y‖ ≤ ρ → ‖a' - y‖ ≤ ρ →
    |chiR χ R a' - chiR χ R a - dchi χ R y (a' - a)| ≤ L * R⁻¹ ^ 2 * ρ * (2 * ρ) := by
  obtain ⟨L, hL, h⟩ := dchi_lip hχ
  refine ⟨L, hL, fun R hR a a' y ρ h1 h2 => ?_⟩
  have hd : ∀ x ∈ Metric.closedBall y ρ, DifferentiableAt ℝ (chiR χ R) x := fun x _ => (contDiff_chiR hχ R).differentiable (by simp) x
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h1
  have hLR : 0 ≤ L * R⁻¹ ^ 2 := by positivity
  have h3 := (convex_closedBall y ρ).norm_image_sub_le_of_norm_fderiv_le' (f := chiR χ R) (φ := dchi χ R y) (C := L * R⁻¹ ^ 2 * ρ) hd
    (fun x hx => (h R hR x y).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hLR)) (mem_closedBall_iff_norm.2 h1)
    (mem_closedBall_iff_norm.2 h2)
  rw [Real.norm_eq_abs] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ‖a' - a‖ = ‖(a' - y) - (a - y)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖a' - y‖ + ‖a - y‖ := norm_sub_le _ _
    _ ≤ 2 * ρ := by linarith

/-! ## The weights -/

/-- The weight of the commutator with the cutoff. -/
@[expose] def thA (b : ℕ) (χ : ℝ → ℝ) (R : ℝ) (e x _y z : JSite) : ℝ :=
  chiR χ R ((jointSiteSites b).pos e - (jointSiteSites b).pos z) - chiR χ R ((jointSiteSites b).pos x - (jointSiteSites b).pos z)

/-- The linear part. -/
@[expose] def thL (b : ℕ) (χ : ℝ → ℝ) (R : ℝ) (e x y z : JSite) : ℝ :=
  dchi χ R ((jointSiteSites b).pos y - (jointSiteSites b).pos z) ((jointSiteSites b).pos e - (jointSiteSites b).pos x)

/-- The remainder. -/
@[expose] def thB (b : ℕ) (χ : ℝ → ℝ) (R : ℝ) (e x y z : JSite) : ℝ := thA b χ R e x y z - thL b χ R e x y z

theorem sq_le_rpow_six {δ : ℝ} (h : 0 ≤ δ) : δ ^ 2 ≤ (1 + δ) ^ (6 : ℝ) := by
  have h1 : (1 + δ) ^ (2 : ℝ) ≤ (1 + δ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_two] at h1
  nlinarith

private theorem near_in {u v : Dir → ℝ} {δ R : ℝ} (h0 : 0 ≤ δ) (h : enorm4 (u - v) ≤ 2 * δ) (hv : enorm4 v < R - 6 * (1 + δ)) : enorm4 u < R := by
  have := YMFlow.Lib.Misc.enorm4_le_add u v; linarith

private theorem near_out {u v : Dir → ℝ} {δ R : ℝ} (h0 : 0 ≤ δ) (h : enorm4 (u - v) ≤ 2 * δ) (hv : 2 * R + 6 * (1 + δ) < enorm4 v) :
    2 * R < enorm4 u := by
  have := YMFlow.Lib.Misc.enorm4_le_add v u; rw [YMFlow.Lib.Misc.enorm4_sub_comm] at this; linarith

theorem thOk_A (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ThOk b (fun R => L * R⁻¹) 6 (thA b χ) := by
  obtain ⟨L, hL, h⟩ := YMFlow.Lib.Misc.chiR_sub_le hχ
  refine ⟨4 * L, by positivity, fun R hR e x y z v δ hδ h1 h2 _ => ⟨?_, fun h0 => ⟨?_, ?_⟩⟩⟩
  · have hR0 : 0 < R := by linarith
    have hd := enorm4_tri ((jointSiteSites b).pos e - (jointSiteSites b).pos z) v ((jointSiteSites b).pos x - (jointSiteSites b).pos z)
    rw [← YMFlow.Lib.Misc.enorm4_sub_comm v] at hd
    have h6 := one_le_rpow_six hδ
    refine (h R hR0 _ _).trans ?_
    rw [div_eq_mul_inv]
    have hRi : 0 < R⁻¹ := inv_pos.2 hR0
    calc _ ≤ L * (4 * δ) * R⁻¹ := by gcongr; linarith
      _ ≤ _ := by nlinarith [mul_nonneg hL hRi.le]
  · by_contra hv
    push Not at hv
    refine h0 ?_
    rw [thA, YMFlow.Lib.Misc.chiR_one hχ (by linarith) (near_in hδ h1 hv).le, YMFlow.Lib.Misc.chiR_one hχ (by linarith) (near_in hδ h2 hv).le, sub_self]
  · by_contra hv
    push Not at hv
    refine h0 ?_
    rw [thA, YMFlow.Lib.Misc.chiR_zero hχ (by linarith) (near_out hδ h1 hv).le, YMFlow.Lib.Misc.chiR_zero hχ (by linarith) (near_out hδ h2 hv).le, sub_self]

theorem thOk_B (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ThOk b (fun R => L * R⁻¹ ^ 2) 6 (thB b χ) := by
  obtain ⟨L, hL, h⟩ := chiR_taylor hχ
  refine ⟨32 * L, by positivity, fun R hR e x y z v δ hδ h1 h2 h3 => ⟨?_, fun h0 => ⟨?_, ?_⟩⟩⟩
  · have hR0 : 0 < R := by linarith
    have hd : ∀ u, enorm4 (u - v) ≤ 2 * δ → ‖u - ((jointSiteSites b).pos y - (jointSiteSites b).pos z)‖ ≤ 4 * δ := fun u hu => by
      have := enorm4_tri u v ((jointSiteSites b).pos y - (jointSiteSites b).pos z)
      rw [← YMFlow.Lib.Misc.enorm4_sub_comm v] at this
      linarith [Lib.Poly.norm_le_enorm4 (u - ((jointSiteSites b).pos y - (jointSiteSites b).pos z))]
    have h4 := h R hR0 _ _ _ (4 * δ) (hd _ h2) (hd _ h1)
    rw [sub_sub_sub_cancel_right] at h4
    refine h4.trans ?_
    have h6 := sq_le_rpow_six hδ
    calc L * R⁻¹ ^ 2 * (4 * δ) * (2 * (4 * δ)) = 32 * L * R⁻¹ ^ 2 * δ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  · by_contra hv
    push Not at hv
    refine h0 ?_
    rw [thB, thA, thL, YMFlow.Lib.Misc.chiR_one hχ (by linarith) (near_in hδ h1 hv).le, YMFlow.Lib.Misc.chiR_one hχ (by linarith) (near_in hδ h2 hv).le,
      dchi_inner hχ (by linarith) (near_in hδ h3 hv)]
    simp
  · by_contra hv
    push Not at hv
    refine h0 ?_
    rw [thB, thA, thL, YMFlow.Lib.Misc.chiR_zero hχ (by linarith) (near_out hδ h1 hv).le, YMFlow.Lib.Misc.chiR_zero hχ (by linarith) (near_out hδ h2 hv).le,
      dchi_outer hχ (by linarith) (near_out hδ h3 hv)]
    simp

/-! ## Bounds for the convergence -/

theorem thA_bdd (hχ : IsCutoff χ) (R : ℝ) : ∃ B, ∀ e x y z,
    |thA b χ R e x y z| ≤ B * (1 + enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x)) := by
  refine ⟨2, fun e x y z => ?_⟩
  have h1 := YMFlow.Lib.Misc.chiR_abs hχ R ((jointSiteSites b).pos e - (jointSiteSites b).pos z)
  have h2 := YMFlow.Lib.Misc.chiR_abs hχ R ((jointSiteSites b).pos x - (jointSiteSites b).pos z)
  have h3 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos e - (jointSiteSites b).pos x)
  have h4 := abs_sub (chiR χ R ((jointSiteSites b).pos e - (jointSiteSites b).pos z)) (chiR χ R ((jointSiteSites b).pos x - (jointSiteSites b).pos z))
  unfold thA; linarith

theorem dchi_bdd (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 0 < R → ∀ y, ‖dchi χ R y‖ ≤ L * R⁻¹ := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Dir → ℝ) 3).exists_bound_of_continuousOn
    ((contDiff_chiR hχ 1).continuous_fderiv (by simp)).continuousOn
  have hb : ∀ y, ‖dchi χ 1 y‖ ≤ max L 0 := fun y => by
    by_cases h : ‖y‖ ≤ 3
    · exact (hL y (mem_closedBall_zero_iff.2 h)).trans (le_max_left _ _)
    · push Not at h
      rw [dchi_outer hχ one_pos (by linarith [Lib.Poly.norm_le_enorm4 y]), norm_zero]; exact le_max_right _ _
  refine ⟨max L 0, le_max_right _ _, fun R hR y => ?_⟩
  rw [dchi_scale hχ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) (inv_pos.2 hR).le

theorem thL_bdd (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) : ∃ B, ∀ e x y z,
    |thL b χ R e x y z| ≤ B * (1 + enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x)) := by
  obtain ⟨L, hL, h⟩ := dchi_bdd hχ
  have hR0 : 0 < R := by linarith
  refine ⟨L * R⁻¹, fun e x y z => ?_⟩
  have h1 := (dchi χ R ((jointSiteSites b).pos y - (jointSiteSites b).pos z)).le_opNorm ((jointSiteSites b).pos e - (jointSiteSites b).pos x)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_mul (h R hR0 _) ?_ (norm_nonneg _) (by positivity))
  linarith [Lib.Poly.norm_le_enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x)]

theorem thB_bdd (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) : ∃ B, ∀ e x y z,
    |thB b χ R e x y z| ≤ B * (1 + enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x)) := by
  obtain ⟨B, hB⟩ := thA_bdd (b := b) hχ R
  obtain ⟨B', hB'⟩ := thL_bdd (b := b) hχ hR
  refine ⟨B + B', fun e x y z => ?_⟩
  have h4 := abs_sub (thA b χ R e x y z) (thL b χ R e x y z)
  unfold thB
  linarith [hB e x y z, hB' e x y z]

end YMFlow.M3.Proofs.Compare
