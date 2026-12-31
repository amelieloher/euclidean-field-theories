module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
public import KPZ.Statements.Sec10.Stationary
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Sec11.Derivative.StationaryStart
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The rescaled stationary height has a tight global linear envelope -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- The annular moment bound for the stationary shape gives a global linear
envelope in the reference units. The centering is taken before smoothing. -/
public theorem eventually_rescaled_height
    {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw) (hheight : StationaryHeightBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {S : ℕ → StationaryScale η Cw} (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    (s : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n in atTop,
      (S n).P {ω | ¬ ∀ x : Plane,
        |smoothedHeight 1 (center (S n).side ((S n).H (s n) ω)) ((S n).radius η • x) -
          smoothedHeight 1 (center (S n).side ((S n).H (s n) ω)) 0| ≤
          B * (S n).size η (S n).T * (1 + ‖x‖)} < ENNReal.ofReal ε := by
  obtain ⟨K, _, hheight⟩ := hheight η Cw hCw
  obtain ⟨C, hC, hheight⟩ := hheight 1 le_rfl
  let B : ℝ := 2 * C / ε
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  have hside := eventually_box_threshold hS hG zero_lt_one K
  filter_upwards [hside, hS.1.eventually_ge_atTop (2 : ℝ)] with n hside hnT
  let H (ω : (S n).Ω) := center (S n).side ((S n).H (s n) ω)
  let A := (S n).size η (S n).T
  let R := (S n).radius η
  let Y (x : Plane) (ω : (S n).Ω) := smoothedHeight 1 (H ω) (R • x) - smoothedHeight 1 (H ω) 0
  let X (ω : (S n).Ω) := ⨆ x : Plane,
    ENNReal.ofReal (|Y x ω| / (1 + ‖x‖) ^ (9 / 10 : ℝ))
  have hA : 0 < A := zero_lt_one.trans_le
    (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp (S n).T)
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos (by linarith : 0 < (S n).T) hA)
  have hR' : K * R ≤ (S n).side.toReal := by simpa only [mul_one, R, KernelScale.radius] using hside
  have hX : MemLp X 1 (S n).P ∧ eLpNorm X 1 (S n).P ≤ ENNReal.ofReal (C * A) := by
    have hh := (hheight (S n).side (S n).side_ge (S n).side_lt (S n).Ωp (S n).Pp (S n).ξp
      (S n).whiteP (S n).Ω (S n).P (Foundations.Future.shiftNoiseToZero (S n).ξ (s n))
      (shifted_start_white (S n) (s n)) (S n).d (S n).v (S n).window
      (S n).μ (S n).stationaryMeasure H (LimitHeights.centered_measurable (S n) (s n))
      ((S n).heightLaw (s n)) (centered_start_indep (S n) (s n)) 0).1 (S n).T hnT hR'
    have hnorm (x : Plane) : ‖R • x - 0‖ / R = ‖x‖ := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg hR.le]
      field_simp
    have hsurj : Function.Surjective (fun x : Plane => R • x) := by
      intro x
      exact ⟨R⁻¹ • x, by
        change R • (R⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
    let V (ω : (S n).Ω) (x : Plane) := ENNReal.ofReal
      (|smoothedHeight 1 (H ω) x - smoothedHeight 1 (H ω) 0| /
        (1 + ‖x - 0‖ / R) ^ (9 / 10 : ℝ))
    have hXX : (fun ω => ⨆ x, V ω x) = X := by
      funext ω
      rw [← hsurj.iSup_comp (V ω)]
      simp only [V, hnorm, X, Y]
    change MemLp (fun ω => ⨆ x, V ω x) (ENNReal.ofReal 1) (S n).P ∧
      eLpNorm (fun ω => ⨆ x, V ω x) (ENNReal.ofReal 1) (S n).P ≤ ENNReal.ofReal (C * A) at hh
    simpa only [hXX, ENNReal.ofReal_one] using hh
  have hm := hX.1.aestronglyMeasurable
  have he : eLpNorm X 1 (S n).P = ∫⁻ ω, X ω ∂(S n).P := by
    rw [eLpNorm_one_eq_lintegral_enorm hm]
    rfl
  have hint := he ▸ hX.2
  have hinc : {ω | ¬ ∀ x : Plane, |Y x ω| ≤ B * A * (1 + ‖x‖)} ⊆
      {ω | ENNReal.ofReal (B * A) ≤ X ω} := by
    intro ω hω
    by_contra hb
    have hx : X ω ≤ ENNReal.ofReal (B * A) := (lt_of_not_ge hb).le
    apply hω
    intro x
    have hden : 0 < 1 + ‖x‖ := by positivity
    have hpow : (1 + ‖x‖) ^ (9 / 10 : ℝ) ≤ 1 + ‖x‖ := by
      calc
        _ ≤ (1 + ‖x‖) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
        _ = _ := Real.rpow_one _
    have hxy : ENNReal.ofReal (|Y x ω| / (1 + ‖x‖) ^ (9 / 10 : ℝ)) ≤ ENNReal.ofReal (B * A) :=
      (le_iSup (fun x' : Plane => ENNReal.ofReal (|Y x' ω| / (1 + ‖x'‖) ^ (9 / 10 : ℝ))) x).trans hx
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.le hA.le)).1 hxy
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hden _)).1 hreal).trans
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB.le hA.le))
  have hεhalf : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    ENNReal.ofReal_lt_ofReal_iff'.2 ⟨half_lt_self hε, hε⟩
  apply (measure_mono hinc).trans_lt
  refine (meas_ge_le_lintegral_div (μ := (S n).P) hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (mul_pos hB hA)).ne' ENNReal.ofReal_ne_top).trans_lt ?_
  refine lt_of_le_of_lt ?_ hεhalf
  calc
    _ ≤ ENNReal.ofReal (C * A) / ENNReal.ofReal (B * A) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos (mul_pos hB hA)]
      congr 1
      dsimp [B]
      field_simp

end KPZ.DerivativeProof
