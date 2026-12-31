module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Energy
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Sec05.Energy.Annealed
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Sec05.Energy.Tails
import KPZ.Proofs.Sec05.Energy.Unit
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Contraction
import KPZ.Proofs.Sec05.Kernel.Coupling

/-!
# Excess bounds at admissible times

This is Step 1 of the proof of Proposition 5.10, with the unit torus comparison
also covering unbounded smoothing times.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.Energy

open Foundations.HeightHeat

@[expose] public noncomputable def normalizedDensity (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (s r : ℝ) (h : Height) : ℝ :=
  pairDensity η l r (maximiser s h 0) / gammaFactor η d v r

public theorem measurable_normalizedDensity (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} (hl : 0 < l)
    (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Measurable (normalizedDensity η d v l s r) := by
  have H := (measurable_pairDensity_maximiser η hl hr).comp
    (show Measurable (fun h : Height => (s, h)) from measurable_const.prodMk measurable_id)
  exact H.div_const _

/-- Uniform in the torus size, the cutoff and the scale. -/
@[expose] public noncomputable def timeExcessConstant (α : ℝ) :=
  max 16 ((heatRowConstant 1 ^ 4) ^ α) / (α - 1)

public theorem timeExcessConstant_pos {α : ℝ} (hα : 1 < α) : 0 < timeExcessConstant α :=
  div_pos ((by norm_num : (0 : ℝ) < 16).trans_le (le_max_left _ _)) (sub_pos.mpr hα)

public theorem admissible_excess (hI : Foundations.StationaryInvariance.Stmt)
    {η : Mollifier} {u₀ d v : ℝ} (hw : WeakCoupling η u₀ d v)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {r : ℝ} (hdr : d ≤ r) (hr₁ : r ≤ 1) {s : ℝ} (hs : IsAdmissibleTime l s)
    {α M K : ℝ} (hα : 1 < α) (hM : 0 ≤ M) (hK : 0 < K)
    (htail : ∀ t > 0, μ {h | t < normalizedDensity η d v l 1 r h} ≤
      ENNReal.ofReal (M / t ^ α)) :
    (∫⁻ h, ENNReal.ofReal (max (normalizedDensity η d v l s r h - K) 0) ∂μ) ≤
      ENNReal.ofReal (timeExcessConstant α * M * K ^ (1 - α)) := by
  let γ := gammaFactor η d v r
  let X := fun s => normalizedDensity η d v l s r
  let B := max 16 ((heatRowConstant 1 ^ 4) ^ α)
  have hB : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 16).trans (le_max_left _ _)
  have hγ := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hr₁)
  have hr := hw.d_pos.trans_le hdr
  have hl₀ := zero_lt_one.trans_le hl
  have hrl : ENNReal.ofReal r ≤ l := (ENNReal.ofReal_le_one.mpr hr₁).trans hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal hdr).trans hrl
  have hex (t : ℝ) (ht : 0 < t) := excess_of_tail
    (measurable_normalizedDensity η d v hl₀ 1 hr) hα hM ht htail
  have hs₁ : 1 ≤ s := hs.1
  rcases hs₁.eq_or_lt with he | hst
  · subst s
    refine (hex K hK).trans (ENNReal.ofReal_le_ofReal ?_)
    change M / (α - 1) * K ^ (1 - α) ≤ B / (α - 1) * M * K ^ (1 - α)
    rw [show B / (α - 1) * M * K ^ (1 - α) = B * (M / (α - 1) * K ^ (1 - α)) by ring]
    exact le_mul_of_one_le_left
      (mul_nonneg (div_nonneg hM (sub_nonneg.mpr hα.le)) (Real.rpow_nonneg hK.le _)) hB
  rcases hs.2 with hs₄ | rfl
  · refine (averaged_excess_mixture hI hw.d_pos hw.v_pos.le hdl hlt hμ hr hrl hst hγ K).trans ?_
    refine (mul_le_mul_of_nonneg_left (hex K hK) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg s)]
    apply ENNReal.ofReal_le_ofReal
    change s ^ 2 * (M / (α - 1) * K ^ (1 - α)) ≤ B / (α - 1) * M * K ^ (1 - α)
    rw [show B / (α - 1) * M * K ^ (1 - α) = B * (M / (α - 1) * K ^ (1 - α)) by ring]
    have hs2 : s ^ 2 ≤ 16 := by
      have hh := mul_nonneg (sub_nonneg.mpr hs₄) (show 0 ≤ 4 + s by linarith)
      nlinarith only [hh]
    exact mul_le_mul_of_nonneg_right (hs2.trans (le_max_left _ _))
      (mul_nonneg (div_nonneg hM (sub_nonneg.mpr hα.le)) (Real.rpow_nonneg hK.le _))
  · let D := heatRowConstant 1 ^ 4
    have hD : 0 < D := pow_pos (zero_lt_one.trans (heatRowConstant_gt_one 1)) _
    have hb (h : Height) (hh : IsPeriodic 1 h) :
        max (X s h - K) 0 ≤ D * max (X 1 h - K / D) 0 := by
      have ht := unit_pairDensity_le η hr hr₁ hs₁ hh
      have ht' : X s h ≤ D * X 1 h := by
        simpa only [X, normalizedDensity, mul_div_assoc] using
          div_le_div_of_nonneg_right ht hγ.le
      rw [mul_max_of_nonneg _ _ hD.le, mul_zero, mul_sub,
        mul_div_cancel₀ _ hD.ne']
      exact max_le_max (sub_le_sub_right ht' _) le_rfl
    have hme : Measurable (fun h => ENNReal.ofReal (max (X 1 h - K / D) 0)) :=
      (((measurable_normalizedDensity η d v hl₀ 1 hr).sub_const _).max measurable_const).ennreal_ofReal
    calc
      _ ≤ ∫⁻ h, ENNReal.ofReal D * ENNReal.ofReal (max (X 1 h - K / D) 0) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hμ.2.1] with h hh
        rw [← ENNReal.ofReal_mul hD.le]
        exact ENNReal.ofReal_le_ofReal (hb h hh.1)
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (M / (α - 1) * (K / D) ^ (1 - α)) := by
        rw [lintegral_const_mul _ hme]
        exact mul_le_mul_of_nonneg_left (hex (K / D) (div_pos hK hD)) bot_le
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hD.le]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.div_rpow hK.le hD.le]
        have he : D * (M / (α - 1) * (K ^ (1 - α) / D ^ (1 - α))) =
            D ^ α * (M / (α - 1) * K ^ (1 - α)) := by
          have hpow : D / D ^ (1 - α) = D ^ α := by
            conv_lhs => arg 1; rw [← Real.rpow_one D]
            rw [← Real.rpow_sub hD]
            congr 1
            ring
          rw [← hpow]
          ring
        rw [he]
        change D ^ α * (M / (α - 1) * K ^ (1 - α)) ≤
          B / (α - 1) * M * K ^ (1 - α)
        rw [show B / (α - 1) * M * K ^ (1 - α) = B * (M / (α - 1) * K ^ (1 - α)) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (div_nonneg hM (sub_nonneg.mpr hα.le)) (Real.rpow_nonneg hK.le _))

public theorem admissible_tail (hI : Foundations.StationaryInvariance.Stmt)
    {η : Mollifier} {u₀ d v : ℝ} (hw : WeakCoupling η u₀ d v)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {r : ℝ} (hdr : d ≤ r) (hr₁ : r ≤ 1) {s : ℝ} (hs : IsAdmissibleTime l s)
    {α M K : ℝ} (hα : 1 < α) (hM : 0 ≤ M) (hK : 0 < K)
    (htail : ∀ t > 0, μ {h | t < normalizedDensity η d v l 1 r h} ≤
      ENNReal.ofReal (M / t ^ α)) :
    μ {h | K < normalizedDensity η d v l s r h} ≤
      ENNReal.ofReal (timeExcessConstant α * 2 ^ α * M / K ^ α) := by
  have h := tail_of_excess (measurable_normalizedDensity η d v (zero_lt_one.trans_le hl) s
    (hw.d_pos.trans_le hdr)) hK
    (admissible_excess hI hw hl hlt hμ hdr hr₁ hs hα hM (show 0 < K / 2 by positivity) htail)
  convert h using 2
  ring

end KPZ.Energy
