module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.OneStep.Weights
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec06.Expansion.LiftedMoment
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Closed.MaximiserEnergy
import KPZ.Proofs.Closed.MeanVelocityPartIdentity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KPZ.Proofs.Sec05.Interval.Constants
import KPZ.Proofs.Foundations.WeakCoordinate.ChangeUnits
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! Terminal smoothing scales and the change of units in Step 1 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

public theorem terminalSchedule_bounds {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    1 ≤ smoothingSchedule l T N ∧ smoothingSchedule l T N ≤ (2 : ℝ) ^ (N + 1) := by
  have hL : 1 ≤ l.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
  induction N with
  | zero =>
    rw [smoothingSchedule]
    constructor <;> norm_num <;> linarith only [hT.1, hT.2]
  | succ N ih =>
    rw [smoothingSchedule, show N.succ + 1 = (N + 1) + 1 by omega,
      pow_succ (2 : ℝ) (N + 1)]
    have hmin : 1 ≤ min (smoothingSchedule l T N) (l.toReal ^ 2) :=
      le_min ih.1 (one_le_pow₀ hL)
    have hle := min_le_left (smoothingSchedule l T N) (l.toReal ^ 2)
    exact ⟨ih.1.trans (le_add_of_nonneg_right (zero_le_one.trans hmin)), by
      calc
        _ ≤ smoothingSchedule l T N + smoothingSchedule l T N := add_le_add_right hle _
        _ ≤ (2 : ℝ) ^ (N + 1) + 2 ^ (N + 1) := add_le_add ih.2 ih.2
        _ = (2 : ℝ) ^ (N + 1) * 2 := by ring⟩

private theorem weightedVariation_le_mass_mul {n : ℕ} (W : (Fin n → Plane) → ℝ)
    (ν : PositionMeasures n) {C : ℝ} (h : ∀ X, W X ≤ C) :
    weightedVariation W ν ≤ ENNReal.ofReal C * ν.totalVariation Set.univ := by
  unfold weightedVariation
  exact (lintegral_mono fun X => ENNReal.ofReal_le_ofReal (h X)).trans_eq (lintegral_const _)

public theorem terminalWeight_saturated {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} {N n : ℕ} (hN : l.toReal ^ 2 ≤ smoothingSchedule l T N)
    (ν : PositionMeasures n) :
    weightedVariation (scheduleWeight l T N) ν ≤
      ENNReal.ofReal (1 + n) * ν.totalVariation Set.univ := by
  apply weightedVariation_le_mass_mul
  intro X
  rw [scheduleWeight, min_eq_right hN, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  apply add_le_add_right
  rw [← div_eq_inv_mul, div_le_iff₀ hL]
  calc
    _ ≤ ∑ _ : Fin n, l.toReal :=
      Finset.sum_le_sum fun i _ => OneStep.torusNorm_le_side (zero_lt_one.trans_le hl) hlt (X i)
    _ = _ := by simp

public theorem terminalCoupling_changeUnits (η : Mollifier) :
    ∃ ū : ℝ, 0 < ū ∧ ∀ {d v : ℝ} {l : ℝ≥0∞} {T : ℝ} {N : ℕ},
      1 ≤ l → l < ⊤ → T ∈ Set.Icc (0 : ℝ) 1 → WeakCoupling η ū d v →
      referenceCoupling η d v * (1 + N) ≤ Real.pi / Real.log 2 →
      let scale := Real.sqrt (smoothingSchedule l T N)
      WeakCoupling η (2 * referenceCoupling η d v) (d / scale) v := by
  obtain ⟨ū, hū, hchange⟩ := Foundations.referenceCouplingChangeUnits η
  refine ⟨ū, hū, ?_⟩
  intro d v l T N hl hlt hT hw hN scale
  let u := referenceCoupling η d v
  obtain ⟨hs, hs₂⟩ := terminalSchedule_bounds hl hlt hT N
  have ha : 1 ≤ scale := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log scale ≤ (1 + (N : ℝ)) * Real.log 2 := by
    change Real.log (Real.sqrt (smoothingSchedule l T N)) ≤ _
    rw [Real.log_sqrt (zero_lt_one.trans_le hs).le]
    have hh := Real.log_le_log (zero_lt_one.trans_le hs) hs₂
    rw [Real.log_pow] at hh
    push_cast at hh
    nlinarith only [hh, mul_nonneg (by positivity : 0 ≤ 1 + (N : ℝ)) hlog₂.le]
  have hprod : u * (Real.log scale / (2 * Real.pi)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
    calc
      u * Real.log scale ≤ u * ((1 + (N : ℝ)) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog hw.coupling_pos.le
      _ = (u * (1 + (N : ℝ))) * Real.log 2 := by ring
      _ ≤ Real.pi := (le_div_iff₀ hlog₂).mp hN
      _ = 1 / 2 * (2 * Real.pi) := by ring
  obtain ⟨hscaled, _, _⟩ :=
    hchange d v hw scale (hw.d_le_one.trans ha) (hprod.trans_lt (by norm_num))
  apply Interval.weakCoupling_mono hscaled
  rw [div_le_iff₀ (by linarith only [hprod])]
  nlinarith only [hprod, mul_nonneg hw.coupling_pos.le
    (show 0 ≤ 1 / 2 - u * (Real.log scale / (2 * Real.pi)) by linarith only [hprod])]

private theorem unitSecondMoment (η : Mollifier) :
    ∃ u₁ C : ℝ, 0 < u₁ ∧ 0 < C ∧
      ∀ {d v : ℝ} {l : ℝ≥0∞} {μ : Measure Height}, WeakCoupling η u₁ d v →
        1 ≤ l → l < ⊤ → IsStationaryLaw η d v l μ →
        Integrable (fun h : Height => ∫ y, ‖y‖ ^ 2 ∂maximiser 1 h 0) μ ∧
        (∫ h : Height, ∫ y, ‖y‖ ^ 2 ∂maximiser 1 h 0 ∂μ) ≤ C := by
  obtain ⟨u₁, C, hu₁, henergy⟩ := maximiserEnergy η 1 le_rfl
  refine ⟨u₁, 2 + |C| * u₁, hu₁, by positivity, ?_⟩
  intro d v l μ hw hl hlt hμ
  have hdl : ENNReal.ofReal d ≤ l :=
    (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  obtain ⟨hi, hbound⟩ :=
    liftedSecondMoment_le_energy hw.d_pos hw.v_pos.le hdl hlt hμ zero_lt_one
  have hp := (meanVelocity_partIdentity η d v l hw.d_pos hw.v_pos.le hdl hlt μ hμ 1 zero_lt_one).2.1
  have he := (henergy d v hw l hl hlt μ hμ 1 ⟨le_rfl, Or.inl (by norm_num)⟩).2
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm hp.aestronglyMeasurable] at he
  refine ⟨hi, hbound.trans ?_⟩
  simp only [mul_one, one_pow, one_mul]
  apply add_le_add_right
  calc
    _ ≤ ‖∫ h : Height, pairing η d v l (maximiser 1 h 0) (maximiser 1 h 0) ∂μ‖ :=
      le_abs_self _
    _ ≤ ENNReal.toReal (∫⁻ h : Height, ‖pairing η d v l (maximiser 1 h 0) (maximiser 1 h 0)‖ₑ ∂μ) := by
      simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (μ := μ)
        (fun h : Height => pairing η d v l (maximiser 1 h 0) (maximiser 1 h 0))
    _ ≤ (ENNReal.ofReal (C * referenceCoupling η d v)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    _ ≤ |C| * u₁ := by
      rw [← ENNReal.toReal_ofReal (show 0 ≤ |C| * u₁ by positivity)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self C) hw.coupling_le
          hw.coupling_pos.le (abs_nonneg C)))

/-- Uniform second moment in the rescaled coordinates before saturation. -/
public theorem terminalSecondMoment (η : Mollifier) :
    ∃ ū C : ℝ, 0 < ū ∧ 0 < C ∧
      ∀ {d v : ℝ} {l : ℝ≥0∞} {T : ℝ} {N : ℕ} {μ : Measure Height},
      1 ≤ l → l < ⊤ → T ∈ Set.Icc (0 : ℝ) 1 → WeakCoupling η ū d v →
      referenceCoupling η d v * (1 + N) ≤ Real.pi / Real.log 2 →
      IsStationaryLaw η d v l μ →
      let s := smoothingSchedule l T N
      s ≤ l.toReal ^ 2 →
      Integrable (fun h : Height => ∫ y, ‖(Real.sqrt s)⁻¹ • y‖ ^ 2 ∂maximiser s h 0) μ ∧
      (∫ h : Height, ∫ y, ‖(Real.sqrt s)⁻¹ • y‖ ^ 2 ∂maximiser s h 0 ∂μ) ≤ C := by
  obtain ⟨u₀, hu₀, hc⟩ := terminalCoupling_changeUnits η
  obtain ⟨u₁, C, hu₁, hC, hm⟩ := unitSecondMoment η
  refine ⟨min u₀ (u₁ / 2), C, lt_min hu₀ (by positivity), hC, ?_⟩
  intro d v l T N μ hl hlt hT hw hN hμ s hsL
  let a := Real.sqrt s
  have hs : 0 < s := zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT N).1
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have haL : a ≤ l.toReal := by
    rw [← Real.sqrt_sq (ENNReal.toReal_nonneg (a := l))]
    exact Real.sqrt_le_sqrt hsL
  have hda : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  let φ (h : Height) : Height := h.comp ⟨fun x => a • x, by fun_prop⟩
  have hφ : Measurable φ := by
    apply ContinuousMap.measurable_iff_eval.2
    exact fun x => ContinuousMap.measurable_eval (a • x)
  have hl' : 1 ≤ l / ENNReal.ofReal a := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
      (Or.inl ENNReal.ofReal_ne_top), one_mul, ← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal haL
  have hlt' := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  have hμ' := Foundations.stationaryUnits η d v l hw.d_pos hw.v_pos.le hda hlt μ hμ a ha
  have hw' := hc hl hlt hT (Interval.weakCoupling_mono hw (min_le_left _ _)) hN
  have hw'' := Interval.weakCoupling_mono hw'
    (show 2 * referenceCoupling η d v ≤ u₁ by
      have hh := hw.coupling_le.trans (min_le_right u₀ (u₁ / 2))
      linarith only [hh])
  obtain ⟨hi, hle⟩ := hm hw'' hl' hlt' hμ'
  let M (h : Height) := ∫ y : Plane, ‖y‖ ^ 2 ∂maximiser 1 h 0
  have he (h : Height) : M (φ h) = ∫ y, ‖a⁻¹ • y‖ ^ 2 ∂maximiser s h 0 := by
    have hh := OneStep.maximiser_rescale ha hs h
    rw [show s / a ^ 2 = 1 by rw [Real.sq_sqrt hs.le, div_self hs.ne']] at hh
    change (∫ y : Plane, ‖y‖ ^ 2
      ∂maximiser 1 (fun x => h (a • x)) 0) = _
    rw [← hh, integral_map (by fun_prop) (by fun_prop)]
  change Integrable M (μ.map φ) at hi
  change (∫ h, M h ∂μ.map φ) ≤ C at hle
  rw [integral_map hφ.aemeasurable hi.aestronglyMeasurable] at hle
  have he' : M ∘ φ = fun h : Height => ∫ y, ‖a⁻¹ • y‖ ^ 2 ∂maximiser s h 0 := funext he
  rw [← he']
  exact ⟨hi.comp_measurable hφ, hle⟩

end KPZ.Expansion
