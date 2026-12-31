module

public import SigmaModel.Statements.JoinCont.Collar
public import SigmaModel.Statements.JoinCont.MeanAssembly
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The initial potential of the collar construction, P2:L4158–4219

Common lemmas for the targets `JoinContRingParameters` and `JoinContCrudeParameters`
(referee C2): the trace defect, the weighted density term, the band in the plateau and the
bound `3 / 4` for the initial potential.
-/

public section

namespace SigmaModel

open MeasureTheory Set JoinContMean

namespace JoinContRingParameters

/-- Trace defect against the trace energy. -/
theorem defect_trace {R ρ B : ℝ} (hρ : Real.exp ρ < R + 2) (hB : 1 ≤ B)
    {v : JoinContField} (hv : JoinContRegular R v) (c : Sph 3)
    (h : joinTraceEnergy v ρ ≤ 16 * B) : joinTraceDefect v c ρ 0 ≤ 24 * Real.sqrt B := by
  set l := Real.sqrt B
  have hl : 1 ≤ l := Real.one_le_sqrt.2 hB
  have hl2 : l ^ 2 = B := Real.sq_sqrt (by linarith)
  have hc := angular_cont hρ hv
  have hr : ∀ θ, joinPolar ρ θ ∈ joinContRegion R := fun θ => by
    simp only [joinContRegion, Metric.mem_ball, dist_zero_right, polar_norm]; exact hρ
  have hcv : Continuous fun θ => v (joinPolar ρ θ) :=
    hv.1.continuousOn.comp_continuous (polar_cont ρ).continuous hr
  have hcd : Continuous fun θ => joinDefect c (v (joinPolar ρ θ)) := by
    unfold joinDefect joinBond; exact continuous_const.sub (continuous_const.inner hcv)
  have h1 : joinTraceDefect v c ρ 0 ≤ ∫ θ in (0:ℝ)..(2 * Real.pi),
      ((l / 2 + 3 / 2) + (1 / (2 * l)) * ‖joinAngularDeriv v ρ θ‖ ^ 2) := by
    unfold joinTraceDefect
    refine intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    have a1 : Real.sqrt (joinDefect c (v (joinPolar ρ θ)) + 0) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [(defect_nn (c := c) (hv.2 _ (hr θ))).2]
    have a2 : Real.sqrt (‖joinAngularDeriv v ρ θ‖ ^ 2 + 0) = ‖joinAngularDeriv v ρ θ‖ := by
      rw [add_zero, Real.sqrt_sq (norm_nonneg _)]
    rw [a2]
    set x := ‖joinAngularDeriv v ρ θ‖
    have a3 : x ≤ l / 2 + 1 / (2 * l) * x ^ 2 := by
      have : 0 ≤ (x - l) ^ 2 / (2 * l) := by positivity
      have e : (x - l) ^ 2 / (2 * l) = l / 2 + 1 / (2 * l) * x ^ 2 - x := by field_simp; ring
      linarith
    linarith
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h1
  change _ ≤ _ + 1 / (2 * l) * joinTraceEnergy v ρ at h1
  have h2 : 1 / (2 * l) * joinTraceEnergy v ρ ≤ 8 * l := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    rw [← hl2]; field_simp; ring
  simp only [sub_zero, smul_eq_mul] at h1
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- The time-weighted density term of the potential against the weighted cutoff energy. -/
theorem density_term {R α t C : ℝ} (hα : 0 < α) {v : JoinContField}
    (hv : JoinContRegular R v) (c : Sph 3) {χ : E2 → ℝ} (hχ : ∀ x, 0 ≤ joinTimeWeight (χ x) t)
    (hi : Integrable (fun x : E2 => ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t))
    (h : (∫ x : E2, ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t) ≤ C) :
    (∫ x in joinContDisk R, (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 *
      joinTimeWeight (χ x) t * Real.sqrt (joinDefect c (v x) + 0)) ≤ 8 / α * C := by
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h1 : (∫ x in joinContDisk R, (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 *
      joinTimeWeight (χ x) t * Real.sqrt (joinDefect c (v x) + 0)) ≤
      ∫ x in joinContDisk R, 8 / α * (‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hi.const_mul _).integrableOn ?_
    · have := hχ x
      positivity
    · refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2
        (ae_of_all _ fun x hx => ?_)
      have hx' : x ∈ joinContRegion R := Metric.closedBall_subset_ball (by linarith) hx
      have a1 : Real.sqrt (joinDefect c (v x) + 0) ≤ Real.sqrt 2 :=
        Real.sqrt_le_sqrt (by linarith [(defect_nn (c := c) (hv.2 _ hx')).2])
      have := hχ x
      change (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t *
        Real.sqrt (joinDefect c (v x) + 0) ≤
        8 / α * (‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t)
      calc _ ≤ (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t *
              Real.sqrt 2 := by gcongr
        _ = 4 * Real.sqrt 2 ^ 2 / α * (‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t) := by ring
        _ = _ := by rw [s2]; ring
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (by positivity)
  exact setIntegral_le_integral hi (ae_of_all _ fun x => mul_nonneg (by positivity) (hχ x))

/-- The band of C1 lies in the plateau of the cutoff. -/
theorem band_plateau {r ρ s : ℝ} (hr : 0 < r) (hs' : s < 1 / 16)
    (hρ : ρ ∈ Icc (Real.log r + 1 / 4) (Real.log r + 3 / 4)) :
    joinContBand ρ s ⊆ joinContAnnulus r (Real.exp 1 * r) ∧
      Real.exp (ρ + 4 * s) < Real.exp 1 * r ∧
      ∀ x ∈ closure (joinContBand ρ s), r ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1 * r := by
  have e1 : r < Real.exp (ρ - 4 * s) := by
    rw [← Real.log_lt_iff_lt_exp hr]; linarith [hρ.1]
  have e2 : Real.exp (ρ + 4 * s) < Real.exp 1 * r := by
    have : Real.exp 1 * r = Real.exp (1 + Real.log r) := by rw [Real.exp_add, Real.exp_log hr]
    rw [this, Real.exp_lt_exp]; linarith [hρ.2]
  have h : joinContBand ρ s ⊆ joinContAnnulus r (Real.exp 1 * r) := fun x hx =>
    ⟨e1.trans hx.1, hx.2.trans e2⟩
  refine ⟨h, e2, fun x hx => ?_⟩
  have hc : IsClosed {x : E2 | r ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1 * r} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact closure_minimal (show joinContBand ρ s ⊆ {x : E2 | r ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1 * r} from
    fun x hx => ⟨(h hx).1.le, (h hx).2.le⟩) hc hx

/-- The outer radius of the cutoff lies beyond the plateau. -/
theorem outer_gt {a r : ℝ} (ha : 0 < a) (h : a < r) :
    Real.exp 1 * r < 2 * Real.exp 1 * r ^ 2 / a := by
  have hr : 0 < r := ha.trans h
  have e : 0 < Real.exp 1 := Real.exp_pos 1
  rw [lt_div_iff₀ ha]
  have h1 := mul_lt_mul_of_pos_left h (mul_pos e hr)
  have h2 : 0 < Real.exp 1 * r * r := by positivity
  nlinarith

/-- Common estimate of the initial potential. -/
theorem potential_start {R α ν A ρ s B t C : ℝ} (hα : 0 < α) (hν : ν ≤ α / 4)
    (hA : 0 < A) (hB : 1 ≤ B) (hs : 0 < s) (ht : 0 ≤ t) (hρ : Real.exp ρ < R + 2)
    {v : JoinContField} (hv : JoinContRegular R v) (c : Sph 3) {χ : E2 → ℝ}
    (hi : Integrable (fun x : E2 => ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t))
    (h : (∫ x : E2, ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t) ≤ C) (hC : 8 / α * C ≤ 1 / 4)
    (ht' : A * Real.exp (-t) * (24 * Real.sqrt B) ≤ 1 / 8)
    (h1 : joinTraceEnergy v ρ ≤ 16 * B)
    (h2 : joinContEnergy v (joinContBand ρ s) ≤ 64 * s * B) :
    joinContPotential R α ν A ρ s B 0 c χ v v t ≤ 3 / 4 := by
  unfold joinContPotential
  have a1 := density_term (R := R) hα hv c (fun x => (weight_bd (χ x) ht).1) hi h
  have a2 := defect_trace hρ hB hv c h1
  have a3 : A * Real.exp (-t) * joinTraceDefect v c ρ 0 ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left a2 (by positivity)).trans ht'
  have a4 : joinTraceEnergy v ρ / (16 * B) ≤ 1 := (div_le_one (by positivity)).2 h1
  have a5 : joinContEnergy v (joinContBand ρ s) / (64 * s * B) ≤ 1 :=
    (div_le_one (by positivity)).2 h2
  have a6 : (joinContEnergy v (joinContDisk R) - joinContEnergy v (joinContDisk R) + ν) / α ≤
      1 / 4 := by
    rw [sub_self, zero_add, div_le_iff₀ hα]; linarith
  linarith

end JoinContRingParameters

end SigmaModel
