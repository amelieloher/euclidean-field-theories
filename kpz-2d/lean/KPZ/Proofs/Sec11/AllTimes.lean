module

import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Common.LimitMeasurability
import KPZ.Proofs.Sec11.GoodScales.Coordinates
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Units
import KPZ.Statements.Sec11.LimitInstances
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sec11.AllTimes.Pathwise

/-! The simultaneous full-measure event for Theorem 11.1(i) (the proof of Theorem 11.1). -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZ

private theorem linear_height_of_weighted (h : LimitHeight) (a : ℝ)
    (hw : weightedHeight (fun x => h (a, x) - h (a, 0)) < ⊤) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x : Plane, h (a, x) ≤ H * (1 + ‖x‖) := by
  let W := weightedHeight (fun x => h (a, x) - h (a, 0))
  refine ⟨W.toReal + |h (a, 0)|, by positivity, ?_⟩
  intro x
  have hb : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hwx : ENNReal.ofReal (|h (a, x) - h (a, 0)| / (1 + ‖x‖) ^ (9 / 10 : ℝ)) ≤ W :=
    le_iSup (fun y : Plane => ENNReal.ofReal
      (|h (a, y) - h (a, 0)| / (1 + ‖y‖) ^ (9 / 10 : ℝ))) x
  have hpos : 0 < (1 + ‖x‖) ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hx := ENNReal.toReal_mono hw.ne hwx
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hpos.le)] at hx
  have hpower : (1 + ‖x‖) ^ (9 / 10 : ℝ) ≤ 1 + ‖x‖ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb
      (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have hcenter := ((div_le_iff₀ hpos).1 hx).trans
    (mul_le_mul_of_nonneg_left hpower ENNReal.toReal_nonneg)
  have hanchor := mul_le_mul_of_nonneg_left hb (abs_nonneg (h (a, 0)))
  linarith only [le_abs_self (h (a, x) - h (a, 0)), le_abs_self (h (a, 0)), hcenter, hanchor]

/-- The two attained maximization identities hold simultaneously at all ordered times. -/
public theorem strong_limit_max_composition_all_times_holds_of
    (h1 : strong_limit_window_bounds.Stmt)
    (h2 : strong_limit_exists_and_fixed_time_properties.Stmt)
    (h3 : strong_limit_rescale_and_moments.Stmt) :
    strong_limit_max_composition_all_times.Stmt := by
  intro η Cw hCw Ω _ P _ Z hZ
  obtain ⟨δ, cStar, G, hG⟩ := KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw
    hCw
  have hδ := hG.1
  let α := δ / (2 + 2 * cStar)
  have hden : 0 < 2 + 2 * cStar := by linarith [hG.2.1]
  have hα : 0 < α := div_pos hδ hden
  have hα1 : α ≤ 1 := (div_le_iff₀ hden).2 (by linarith [hG.2.1])
  obtain ⟨_, _, _, _, _, hunit⟩ := h3 η Cw δ cStar G hCw hG
  obtain ⟨_, _, _, _, hwindow⟩ := h1 η Cw δ cStar G α hCw hG hα le_rfl
  obtain ⟨_, hfixedL, hfixedH, _, _, htranslate, _⟩ := (h2 η Cw hCw).2 Ω P Z hZ
  have hratL : ∀ᵐ ω ∂P, ∀ (a b c : ℚ) (hab : (a : ℝ) < b) (hbc : (b : ℝ) < c),
      HasMaxCompositionAt (Z ω).1 a b c hab hbc := by
    simp only [ae_all_iff]
    exact fun a b c hab hbc => hfixedL a b c hab hbc
  have hratH : ∀ᵐ ω ∂P, ∀ (a b : ℚ) (hab : (a : ℝ) < b),
      HasHeightUpdateAt (Z ω).1 (Z ω).2 a b hab := by
    simp only [ae_all_iff]
    exact fun a b hab => hfixedH a b hab
  have hheight (a : ℚ) : ∀ᵐ ω ∂P, ∃ H : ℝ, 0 ≤ H ∧
      ∀ x : Plane, (Z ω).2 (a, x) ≤ H * (1 + ‖x‖) := by
    let Y := translateLimit a 0 ∘ Z
    have hY : IsStrongLimit η Cw P Y := GoodScalesProof.translate_strongLimit hZ a (htranslate a 0)
    have hYm : Measurable Y := hY.choose_spec.2.1
    let f := fun ω => limitHeightSlice (Y ω).2 0
    have hslice : Measurable (fun h : LimitHeight => limitHeightSlice h 0) :=
      ContinuousMap.measurable_iff_eval.2 fun x => ContinuousMap.measurable_eval ((0 : ℝ), x)
    have hfm : Measurable f := hslice.comp hYm.snd
    have hm := (hunit Ω P Y hY).2.2.2.2.2 1 le_rfl
    simp only [ENNReal.rpow_one] at hm
    have hfin : ∀ᵐ ω ∂P, weightedHeight (f ω) < ⊤ :=
      ae_lt_top (KPZ.measurable_weightedHeight.comp hfm) (hm.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hfin] with ω hw
    apply linear_height_of_weighted
    have he : (f ω : Plane → ℝ) = fun x => (Z ω).2 (a, x) - (Z ω).2 (a, 0) := by
      funext x
      simp only [f, Y, Function.comp_apply, limitHeightSlice, translateLimit,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.sub_apply,
        ContinuousMap.const_apply, zero_add, add_zero]
    rwa [he] at hw
  have hq (r : ℝ) (hr : 0 < r) :
      0 < limitSize P (fun ω => (Z ω).1) r hr ∧
      IsStrongLimit η Cw P (fun ω => rescaleLimit r (limitSize P (fun ω => (Z ω).1) r hr) hr (Z ω)) :=
    ⟨((hunit Ω P Z hZ).1 r hr).2.1, ((hunit Ω P Z hZ).1 r hr).2.2.2⟩
  have hlinear (R : ℕ) : ∀ᵐ ω ∂P, ∃ U : ℝ, 0 ≤ U ∧ ∀ (s t : ℝ) (hst : s < t),
      -(R : ℝ) ≤ s → t ≤ R → ∀ x y, |landscapeGain (Z ω).1 s t hst x y| ≤ U * (1 + ‖x‖ + ‖y‖) := by
    let r : ℝ := R + 1
    have hr : 0 < r := by positivity
    let q := limitSize P (fun ω => (Z ω).1) r hr
    obtain ⟨hq0, hF⟩ := hq r hr
    let b := Real.sqrt (r * q)
    have hb : 0 < b := Real.sqrt_pos.2 (mul_pos hr hq0)
    obtain ⟨U, _, hU, _, hbounds⟩ := hwindow Ω P _ hF (Icc (-1 : ℝ) 1) ordConnected_Icc
      (fun s hs t ht => by linarith [hs.1, ht.2])
    have hwin := hbounds.mono (fun _ hw => hw.1)
    filter_upwards [hwin] with ω hw
    have hU0 : 0 ≤ U ω := zero_le_one.trans (hU ω)
    refine ⟨q * U ω * 2 ^ (δ / 2) * max 1 b⁻¹, by positivity, ?_⟩
    intro s t hst hs ht x y
    have hs' : s / r ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ hr).2 (by dsimp [r]; linarith),
      (div_le_iff₀ hr).2 (by dsimp [r]; linarith)⟩
    have ht' : t / r ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ hr).2 (by dsimp [r]; linarith),
      (div_le_iff₀ hr).2 (by dsimp [r]; linarith)⟩
    have hst' := div_lt_div_of_pos_right hst hr
    have htime (a : ℝ) : r * (a / r) = a := by field_simp
    have hxy (z : Plane) : √(r * q) • (b⁻¹ • z) = z := by
      rw [smul_smul, show √(r * q) * b⁻¹ = 1 from mul_inv_cancel₀ hb.ne', one_smul]
    have h := hw _ _ hst' hs' ht' (b⁻¹ • x) (b⁻¹ • y)
    change |landscapeGain (rescaleLimit r q hr (Z ω)).1 _ _ hst' _ _| ≤ _ at h
    simp only [GoodScalesProof.gain_rescale r q hr hq0, htime, hxy, ← div_eq_inv_mul, abs_div,
      abs_of_pos (show 0 < q from hq0)] at h
    have hA : 1 ≤ 1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖ := by
      linarith only [norm_nonneg (b⁻¹ • x), norm_nonneg (b⁻¹ • y)]
    have hweight : (1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖) ^ α ≤ max 1 b⁻¹ * (1 + ‖x‖ + ‖y‖) := by
      calc
        _ ≤ (1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA hα1
        _ = 1 + b⁻¹ * ‖x‖ + b⁻¹ * ‖y‖ := by
          simp only [Real.rpow_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
        _ ≤ _ := by
          have hx := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b⁻¹) (norm_nonneg x)
          have hy := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b⁻¹) (norm_nonneg y)
          linarith only [hx, hy, le_max_left 1 b⁻¹]
    have hdur : (t / r - s / r) ^ (δ / 2) ≤ 2 ^ (δ / 2) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hst'.le) (by linarith [hs'.1, ht'.2]) (by positivity)
    apply (div_le_iff₀ hq0).mp at h
    refine h.trans ?_
    calc
      _ ≤ U ω * 2 ^ (δ / 2) * (max 1 b⁻¹ * (1 + ‖x‖ + ‖y‖)) * q := by gcongr
      _ = _ := by ring
  filter_upwards [hratL, hratH, ae_all_iff.mpr hheight, ae_all_iff.mpr hlinear]
    with ω hL hH hg hw
  exact AllTimesProof.extend_max_identities (Z ω).1 (Z ω).2 hw hL hH hg

end KPZ
