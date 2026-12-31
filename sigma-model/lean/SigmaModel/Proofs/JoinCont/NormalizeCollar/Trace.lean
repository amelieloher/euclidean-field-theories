module

public import SigmaModel.Statements.JoinCont.MeanAssembly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # `JoinContNormalizeCollar`: trace control (C2, P2:L4207–4219) -/

public section

open Set MeasureTheory

namespace SigmaModel.JoinContNormalizeCollar

open JoinContMean (polar_norm polar_cont angular_cont defect_nn)

private theorem chord_le_twice_sqrt (c : Sph 3) {z : Amb 3} (hz : ‖z‖ = 1) :
    ‖z - (c : Amb 3)‖ ≤ 2 * Real.sqrt (joinDefect c z) := by
  have hc : ‖(c : Amb 3)‖ = 1 := by simp
  have hd := (defect_nn (c := c) hz).1
  have hsq : ‖z - (c : Amb 3)‖ ^ 2 = 2 * joinDefect c z := by
    rw [norm_sub_sq_real, hz, hc, real_inner_comm (c : Amb 3) z]
    unfold joinDefect joinBond
    ring
  have he := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (joinDefect c z)
  by_contra! h
  have hpos : 0 < ‖z - (c : Amb 3)‖ + 2 * Real.sqrt (joinDefect c z) := by linarith
  nlinarith [mul_pos (sub_pos.mpr h) hpos, sq_nonneg (Real.sqrt (joinDefect c z))]

/-- The trace defect controls the uniform chord distance to the chosen pole. -/
theorem trace_chord {R ρ ε : ℝ} {w : JoinContField} {c : Sph 3}
    (hρ : Real.exp ρ < R + 2) (hw : JoinContRegular R w)
    (hd : joinTraceDefect w c ρ 0 ≤ ε) (θ : ℝ) :
    ‖w (joinPolar ρ θ) - (c : Amb 3)‖ ≤ 3 * ε := by
  let f := fun a => w (joinPolar ρ a)
  let g := fun a => ‖deriv f a‖
  let k := fun a => Real.sqrt (joinDefect c (f a))
  let b := 2 * Real.pi
  have hb : 0 < b := by dsimp [b]; positivity
  have hm (a) : joinPolar ρ a ∈ joinContRegion R := by
    simpa only [joinContRegion, Metric.mem_ball, dist_zero_right, polar_norm] using hρ
  have hf (a) : DifferentiableAt ℝ f a :=
    ((hw.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hm a))).comp
      a (polar_cont ρ).contDiffAt).differentiableAt (by norm_num)
  have hg : Continuous g := (angular_cont hρ hw).norm
  have hfn : Continuous f := continuous_iff_continuousAt.mpr fun a => (hf a).continuousAt
  have hk : Continuous k :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.inner hfn))
  have hsplit : (∫ a in 0..b, g a) + (∫ a in 0..b, k a) ≤ ε := by
    rw [← intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hk.intervalIntegrable _ _)]
    simpa only [joinTraceDefect, add_zero, Real.sqrt_sq (norm_nonneg _),
      joinAngularDeriv] using hd
  have hgi : 0 ≤ ∫ a in 0..b, g a :=
    intervalIntegral.integral_nonneg hb.le fun _ _ => norm_nonneg _
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hb.le) hk.continuousOn
  have hka : k a ≤ ε := by
    have hh := intervalIntegral.integral_mono_on hb.le
      (continuous_const.intervalIntegrable (μ := volume) (a := 0) (b := b))
      (hk.intervalIntegrable _ _) (fun y hy => hmin hy)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
    have hb' : 1 ≤ b := by dsimp [b]; linarith [Real.pi_gt_three]
    have hm' : k a ≤ b * k a := by
      simpa using mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg (joinDefect c (f a)))
    linarith
  have hper : Function.Periodic f b := by
    intro a
    change w (joinPolar ρ (a + b)) = w (joinPolar ρ a)
    rw [joinPolar, joinPolar, Real.cos_periodic a, Real.sin_periodic a]
  let u := toIocMod hb 0 θ
  have hu : u ∈ Icc 0 b := by
    have h := toIocMod_mem_Ioc hb 0 θ
    exact ⟨h.1.le, by simpa using h.2⟩
  have hfu : f θ = f u := by
    conv_lhs => rw [← toIocMod_add_toIocDiv_zsmul hb 0 θ]
    exact (hper.zsmul (toIocDiv hb 0 θ)) u
  have hosc : ‖f u - f a‖ ≤ ∫ a in 0..b, g a := by
    rw [← intervalIntegral.integral_deriv_eq_sub (fun y _ => hf y)
      ((angular_cont hρ hw).intervalIntegrable a u), intervalIntegral.integral_of_le hb.le]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_set (hg.intervalIntegrable 0 b).1
        (ae_of_all _ fun _ => norm_nonneg _)
        ((uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hu)).eventuallyLE.trans
          ((Ioc_ae_eq_Icc (μ := volume) (a := 0) (b := b)).symm.le)))
  change ‖f θ - (c : Amb 3)‖ ≤ _
  rw [hfu]
  have hc := chord_le_twice_sqrt c (hw.2 _ (hm a))
  change ‖f a - (c : Amb 3)‖ ≤ 2 * k a at hc
  calc
    _ ≤ ‖f u - f a‖ + ‖f a - (c : Amb 3)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (f u) (f a) (c : Amb 3)
    _ ≤ _ := by
      have hki : 0 ≤ ∫ a in 0..b, k a :=
        intervalIntegral.integral_nonneg hb.le fun _ _ => Real.sqrt_nonneg _
      rw [show 3 * ε = ε + 2 * ε by ring]
      exact add_le_add (hosc.trans (by linarith only [hsplit, hki]))
        (hc.trans (mul_le_mul_of_nonneg_left hka (by norm_num)))

/-- Every nonzero plane point has log-polar coordinates. -/
theorem exists_joinPolar {x : E2} (hx : x ≠ 0) :
    ∃ θ, joinPolar (Real.log ‖x‖) θ = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hn : ‖z‖ = ‖x‖ := by
    have h := Complex.sq_norm z
    have hx' := EuclideanSpace.norm_sq_eq x
    rw [Fin.sum_univ_two] at hx'
    simp only [Real.norm_eq_abs, sq_abs] at hx'
    rw [Complex.normSq_apply] at h
    change ‖z‖ ^ 2 = x 0 * x 0 + x 1 * x 1 at h
    have he : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hx']
      convert h using 1
      ring
    exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp he
  have hz : z ≠ 0 := norm_pos_iff.mp (hn ▸ norm_pos_iff.mpr hx)
  refine ⟨z.arg, ?_⟩
  rw [joinPolar, Real.exp_log (norm_pos_iff.mpr hx), ← hn, Complex.cos_arg hz, Complex.sin_arg]
  ext i
  fin_cases i <;> change ‖z‖ * (_ / ‖z‖) = _
  · exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)
  · exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)

end SigmaModel.JoinContNormalizeCollar
